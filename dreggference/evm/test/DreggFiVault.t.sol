// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiSpineBridge, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {
    DreggFiLeanFixture,
    HookTokenFlashSolver,
    MockERC20,
    MockUniswapPool,
    ReentrantHookToken,
    RogueNoSettleSolver,
    UnderpayingFlashSolver,
    ZeroCapitalUniswapSolver
} from "./DreggFiTestHelpers.sol";

/// @notice `DreggFiVault` behaviour on the Lean-emitted bytecode (`artifacts/DreggFiVault.bin`).
contract DreggFiVaultTest is DreggFiLeanFixture {
    MockUniswapPool internal uniswap;

    function setUp() public {
        _deployFixture();
        uniswap = new MockUniswapPool(usdc);
        // Seed deep mock Uniswap liquidity: 100 ETH <-> 320,000 USDC (~3,200 USDC/ETH).
        vm.deal(address(this), 200 ether);
        usdc.mint(address(this), 500_000e6);
        usdc.approve(address(uniswap), 320_000e6);
        uniswap.seedLiquidity{value: 100 ether}(320_000e6);
    }

    // -------------------------------------------------------------------------
    // 1. ETH & ERC-20 Shielded Deposit + 2-in / 3-out Private Spend
    // -------------------------------------------------------------------------

    function test_ShieldedEthAndErc20DepositAndPrivateSpend() public {
        bytes32 ownerRoot = keccak256("maker.owner.root");
        bytes24 saltEth = bytes24(keccak256("salt.eth.1"));
        bytes24 saltUsdc = bytes24(keccak256("salt.usdc.1"));

        vm.prank(MAKER);
        (uint32 idx0, bytes32 cmEth) = vault.depositEth{value: 5 ether}(ownerRoot, bytes32(0), saltEth);
        assertEq(idx0, 0);
        assertEq(cmEth, DreggFiTypes.noteCommitment(DreggFiTypes.NATIVE_ASSET, 5 ether, ownerRoot, bytes32(0), saltEth));
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 5 ether);
        assertEq(address(vault).balance, 5 ether);

        vm.startPrank(MAKER);
        usdc.approve(address(vault), 10_000e6);
        (uint32 idx1, bytes32 cmUsdc) = vault.depositErc20(address(usdc), 10_000e6, ownerRoot, bytes32(0), saltUsdc);
        vm.stopPrank();
        assertEq(idx1, 1);
        assertEq(vault.nextLeafIndex(), 2);
        assertEq(
            cmUsdc,
            DreggFiTypes.noteCommitment(DreggFiTypes.assetFromToken(address(usdc)), 10_000e6, ownerRoot, bytes32(0), saltUsdc)
        );
        assertEq(vault.vaultLiability(DreggFiTypes.assetFromToken(address(usdc))), 10_000e6);

        // Execute private spend withdrawing 2 ETH publicly and creating 2 shielded change notes.
        bytes32 nf0 = DreggFiTypes.noteNullifier(keccak256("sk.maker"), cmEth, 0, vault.poolScope());
        bytes32 nf1 = keccak256("dummy.nf1");
        bytes32 cmOut0 = DreggFiTypes.noteCommitment(DreggFiTypes.NATIVE_ASSET, 3 ether, ownerRoot, bytes32(0), bytes24(keccak256("chg")));

        IDreggFiVault.SpendParams memory sp = IDreggFiVault.SpendParams({
            poolRoot: vault.currentRoot(),
            nf0: nf0,
            nf1: nf1,
            cmOut: [cmOut0, bytes32(0), bytes32(0)],
            pubAsset: DreggFiTypes.NATIVE_ASSET,
            pubOut: 2 ether,
            recipient: RECIPIENT,
            memoHash: keccak256("memo.private.spend")
        });

        bytes memory proof = _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(sp));
        uint256 recipBefore = RECIPIENT.balance;
        vault.spendPrivate(sp, proof);

        assertEq(RECIPIENT.balance - recipBefore, 2 ether);
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 3 ether);
        assertEq(address(vault).balance, 3 ether);
        assertEq(vault.nextLeafIndex(), 3);
        assertTrue(vault.nullifiers(nf0));
        assertTrue(vault.nullifiers(nf1));
    }

    // -------------------------------------------------------------------------
    // 2. Double-Nullifier & Forged Proof Revert Teeth
    // -------------------------------------------------------------------------

    function test_DoubleNullifierAndForgedProofReverts() public {
        vm.prank(MAKER);
        (, bytes32 cm) = vault.depositEth{value: 2 ether}(keccak256("own"), bytes32(0), bytes24(keccak256("s")));

        bytes32 nf0 = DreggFiTypes.noteNullifier(keccak256("sk"), cm, 0, vault.poolScope());
        bytes32 nf1 = keccak256("dummy.nf.2");

        // Duplicate nf0 == nf1 must revert.
        IDreggFiVault.SpendParams memory dup = IDreggFiVault.SpendParams({
            poolRoot: vault.currentRoot(),
            nf0: nf0,
            nf1: nf0,
            cmOut: [bytes32(0), bytes32(0), bytes32(0)],
            pubAsset: DreggFiTypes.NATIVE_ASSET,
            pubOut: 1 ether,
            recipient: RECIPIENT,
            memoHash: bytes32(0)
        });
        vm.expectRevert(IDreggFiVault.DuplicateNullifier.selector);
        vault.spendPrivate(dup, "");

        // Forged proof must revert.
        IDreggFiVault.SpendParams memory sp = IDreggFiVault.SpendParams({
            poolRoot: vault.currentRoot(),
            nf0: nf0,
            nf1: nf1,
            cmOut: [bytes32(0), bytes32(0), bytes32(0)],
            pubAsset: DreggFiTypes.NATIVE_ASSET,
            pubOut: 1 ether,
            recipient: RECIPIENT,
            memoHash: bytes32(0)
        });
        vm.expectRevert(IDreggFiVault.InvalidProof.selector);
        vault.spendPrivate(sp, abi.encode(keccak256("fake"), uint256(0), new bytes32[](0)));

        // Valid spend succeeds once.
        bytes memory proof = _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(sp));
        vault.spendPrivate(sp, proof);

        // Replay of spent nullifier MUST revert!
        vm.expectRevert(IDreggFiVault.NullifierAlreadySpent.selector);
        vault.spendPrivate(sp, proof);
    }

    // -------------------------------------------------------------------------
    // 3. Zero-Capital Atomic Flash-Fill via Mock Uniswap Pool (Rolling Partial Fill!)
    // -------------------------------------------------------------------------

    function test_ZeroCapitalAtomicFlashFillWithMockUniswap() public {
        ZeroCapitalUniswapSolver solver = new ZeroCapitalUniswapSolver(vault, uniswap, usdc);
        assertEq(address(solver).balance, 0);
        assertEq(usdc.balanceOf(address(solver)), 0);

        bytes32 usdcAsset = DreggFiTypes.assetFromToken(address(usdc));
        DreggFiTypes.LocalCoReceiptTerms memory terms = DreggFiTypes.LocalCoReceiptTerms({
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            buyAsset: usdcAsset,
            totalSell: 2 ether,
            startMinBuy: 6_200e6,
            endMinBuy: 6_000e6,
            auctionStart: uint64(block.timestamp),
            auctionEnd: uint64(block.timestamp + 600),
            expiryTimestamp: uint64(block.timestamp + 3600),
            minLot: 0.5 ether,
            receivePrecommit: keccak256("maker.receive.precommit"),
            ownerRoot: keccak256("maker.owner.root"),
            busPortCommit: keccak256("bus.port.commit"),
            nonce: keccak256("order.nonce.1")
        });

        bytes32 appTag = DreggFiTypes.localCoReceiptAppTag(terms);
        bytes32 orderOwnerRoot = keccak256("order.owner.with.fillkey");
        vm.prank(MAKER);
        (, bytes32 orderCm) = vault.depositEth{value: 2 ether}(orderOwnerRoot, appTag, bytes24(keccak256("ord.salt")));

        // Partial fill of 1 ETH out of 2 ETH at midpoint of Dutch auction (floor = 6100 USDC => 3050 USDC for 1 ETH).
        vm.warp(block.timestamp + 300);
        bytes32 nf = DreggFiTypes.noteNullifier(keccak256("fill.key"), orderCm, 0, vault.poolScope());
        bytes32 fillTag = keccak256("fill.tag.b1");

        IDreggFiVault.FlashFillParams memory fp = IDreggFiVault.FlashFillParams({
            poolRoot: vault.currentRoot(),
            nullifier: nf,
            terms: terms,
            remSellBefore: 2 ether,
            soldAmount: 1 ether,
            orderOwnerRoot: orderOwnerRoot,
            fillTag: fillTag
        });

        uint128 expectedMinBuy = DreggFiTypes.minBuyForFill(terms, 1 ether, uint64(block.timestamp));
        assertEq(expectedMinBuy, 3_050e6);

        bytes memory proof = _makeSingleReceiptProof(
            FILL_VK,
            vault.flashFillStatementsRoot(fp, expectedMinBuy, address(solver))
        );

        bytes32 lockKey = vault.flashBeginCoReceiptFill(fp, proof, address(solver), "");

        // Verify solver delivered > minBuyRequired via native Uniswap liquidity with 0 upfront capital!
        uint128 delivered = solver.lastBuyDelivered();
        assertTrue(delivered > expectedMinBuy);
        assertEq(address(solver).balance, 0);
        assertEq(usdc.balanceOf(address(solver)), 0);

        // Verify vault solvency & B1 deterministic proceeds + rolling remainder notes!
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 1 ether);
        assertEq(address(vault).balance, 1 ether);
        assertEq(vault.vaultLiability(usdcAsset), delivered);
        assertEq(usdc.balanceOf(address(vault)), delivered);
        assertEq(vault.nextLeafIndex(), 3); // orderCm + buyProceedsCm + remainderCm

        // Lock MUST be deleted after atomic settle.
        (, , , , , , , , , , , bool isOpen) = vault.activeLocks(lockKey);
        assertFalse(isOpen);

        // Maker deterministically recomputes proceeds commitment with ZERO off-chain salt leakage.
        bytes24 expectedProceedsSalt = DreggFiTypes.deriveProceedsSalt(fillTag, nf, vault.poolScope());
        bytes32 expectedProceedsCm = DreggFiTypes.noteCommitment(
            usdcAsset,
            delivered,
            terms.receivePrecommit,
            bytes32(0),
            expectedProceedsSalt
        );
        assertEq(solver.lastProceedsCm(), expectedProceedsCm);

        bytes24 expectedRemSalt = DreggFiTypes.deriveRemainderSalt(nf, 1 ether, vault.poolScope());
        bytes32 expectedRemCm = DreggFiTypes.noteCommitment(
            DreggFiTypes.NATIVE_ASSET,
            1 ether,
            orderOwnerRoot,
            appTag,
            expectedRemSalt
        );
        assertEq(solver.lastRemainderCm(), expectedRemCm);
    }

    // -------------------------------------------------------------------------
    // 4. Flash-Fill Under-Delivery & Unsettled Callback Revert Teeth
    // -------------------------------------------------------------------------

    function test_FlashFillUnderDeliveryAndNoSettleRevertAtomically() public {
        UnderpayingFlashSolver shortSolver = new UnderpayingFlashSolver(vault, usdc);
        RogueNoSettleSolver rogueSolver = new RogueNoSettleSolver();
        usdc.mint(address(shortSolver), 10_000e6);

        bytes32 usdcAsset = DreggFiTypes.assetFromToken(address(usdc));
        DreggFiTypes.LocalCoReceiptTerms memory terms = DreggFiTypes.LocalCoReceiptTerms({
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            buyAsset: usdcAsset,
            totalSell: 1 ether,
            startMinBuy: 3_100e6,
            endMinBuy: 3_100e6,
            auctionStart: uint64(block.timestamp),
            auctionEnd: uint64(block.timestamp),
            expiryTimestamp: uint64(block.timestamp + 3600),
            minLot: 1 ether,
            receivePrecommit: keccak256("maker.recv"),
            ownerRoot: keccak256("maker.own"),
            busPortCommit: bytes32(0),
            nonce: keccak256("nonce.short")
        });

        vm.prank(MAKER);
        (, bytes32 orderCm) = vault.depositEth{value: 1 ether}(
            keccak256("ord.own"),
            DreggFiTypes.localCoReceiptAppTag(terms),
            bytes24(keccak256("s2"))
        );

        bytes32 nf = DreggFiTypes.noteNullifier(keccak256("fk"), orderCm, 0, vault.poolScope());
        IDreggFiVault.FlashFillParams memory fp = IDreggFiVault.FlashFillParams({
            poolRoot: vault.currentRoot(),
            nullifier: nf,
            terms: terms,
            remSellBefore: 1 ether,
            soldAmount: 1 ether,
            orderOwnerRoot: keccak256("ord.own"),
            fillTag: keccak256("ft")
        });

        // Tooth A: delivering minBuyRequired - 1 reverts ShortfallBuyDelivered atomically!
        bytes memory proofShort = _makeSingleReceiptProof(
            FILL_VK,
            vault.flashFillStatementsRoot(fp, 3_100e6, address(shortSolver))
        );
        vm.expectRevert(
            abi.encodeWithSelector(IDreggFiVault.ShortfallBuyDelivered.selector, uint128(3_100e6 - 1), uint128(3_100e6))
        );
        vault.flashBeginCoReceiptFill(fp, proofShort, address(shortSolver), "");

        assertEq(address(vault).balance, 1 ether);
        assertFalse(vault.nullifiers(nf));

        // Tooth B: skipping flashSettleCoReceiptFill reverts UnsettledFlashFill atomically!
        bytes memory proofRogue = _makeSingleReceiptProof(
            FILL_VK,
            vault.flashFillStatementsRoot(fp, 3_100e6, address(rogueSolver))
        );
        vm.expectRevert(IDreggFiVault.UnsettledFlashFill.selector);
        vault.flashBeginCoReceiptFill(fp, proofRogue, address(rogueSolver), "");

        assertEq(address(vault).balance, 1 ether);
        assertEq(address(rogueSolver).balance, 0);
        assertFalse(vault.nullifiers(nf));
    }

    // -------------------------------------------------------------------------
    // 5. Cross-Chain Origin -> Target Fill & Origin Settlement via Spine (Mutual Exclusion!)
    // -------------------------------------------------------------------------

    function test_CrossChainOriginToTargetFillAndSpineSettlement() public {
        // Deploy target-chain vault on Base (chainId = 8453) with its own distinct poolScope!
        vm.chainId(8453);
        IDreggFiVault targetVault = _deployVault(keccak256("dreggfi.base.pool.v1"));
        assertTrue(vault.poolScope() != targetVault.poolScope());

        // Switch back to Origin Chain (chainId = 1).
        vm.chainId(1);
        bytes32 usdcAsset = DreggFiTypes.assetFromToken(address(usdc));
        uint64 expiry = uint64(block.timestamp + 1 hours);

        DreggFiTypes.CrossChainCoReceiptTerms memory terms = DreggFiTypes.CrossChainCoReceiptTerms({
            originChainScope: vault.poolScope(),
            targetChainScope: targetVault.poolScope(),
            originNullifier: keccak256("origin.nf.xc.1"),
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            sellAmount: 3 ether,
            buyAsset: usdcAsset,
            minBuyAmount: 9_000e6,
            receivePrecommit: keccak256("maker.base.recv"),
            ownerRoot: keccak256("maker.owner"),
            targetProceedsCm: bytes32(0),
            expiryTimestamp: expiry,
            drglinkBusCommitLo: keccak256("drglink.bus48.lo"),
            drglinkBusCommitHi: bytes16(keccak256("drglink.bus48.hi")),
            nonce: keccak256("xc.nonce.1")
        });

        // 1. Maker escrows 3 ETH on Origin Chain.
        vm.prank(MAKER);
        bytes32 intentId = vault.escrowCrossChainIntent{value: 3 ether}(terms);
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 3 ether);

        // Wrong-chain tooth: trying to fill on Origin Chain reverts ScopeMismatch!
        vm.startPrank(SOLVER_EOA);
        usdc.approve(address(vault), 9_000e6);
        vm.expectRevert(IDreggFiVault.ScopeMismatch.selector);
        vault.fillCrossChainIntentOnTarget(terms, 9_000e6, SOLVER_EOA);
        vm.stopPrank();

        // 2. Solver fills on Target Chain BEFORE expiry with price improvement (9,100 USDC >= 9,000 USDC).
        vm.startPrank(SOLVER_EOA);
        usdc.approve(address(targetVault), 9_100e6);
        (bytes32 filledId, bytes32 fillKey, bytes32 proceedsCm) =
            targetVault.fillCrossChainIntentOnTarget(terms, 9_100e6, SOLVER_EOA);
        vm.stopPrank();
        assertEq(filledId, intentId);
        assertEq(targetVault.vaultLiability(usdcAsset), 9_100e6);
        assertEq(targetVault.nextLeafIndex(), 1);
        assertTrue(proceedsCm != bytes32(0));

        // Double-fill tooth on Target Chain reverts IntentAlreadyFilled!
        vm.startPrank(SOLVER_EOA);
        usdc.approve(address(targetVault), 9_100e6);
        vm.expectRevert(IDreggFiVault.IntentAlreadyFilled.selector);
        targetVault.fillCrossChainIntentOnTarget(terms, 9_100e6, SOLVER_EOA);
        vm.stopPrank();

        // 3. Layerless Spine settles batch of 1,000 fills (outbox leaf 0 = this cross-chain fill).
        DreggFiTypes.OutboxPayoutClaim memory claim = DreggFiTypes.OutboxPayoutClaim({
            outboxRoot: bytes32(0),
            spineScope: bridge.spineScope(),
            targetChainScope: targetVault.poolScope(),
            intentId: intentId,
            fillKey: fillKey,
            asset: DreggFiTypes.NATIVE_ASSET,
            recipient: SOLVER_EOA,
            amount: 0, // Origin Vault releases the escrowed 3 ETH directly
            payoutNonce: keccak256("payout.nonce.xc.1"),
            fillTimestamp: uint64(block.timestamp),
            drglinkBusCommitLo: terms.drglinkBusCommitLo,
            drglinkBusCommitHi: terms.drglinkBusCommitHi
        });
        bytes32 leaf0 = DreggFiTypes.outboxLeafHash(claim);
        bytes32 sibling0 = keccak256("other.fill.999");
        bytes32 outboxRoot = DreggFiTypes.merkleNodeHash(leaf0, sibling0);
        claim.outboxRoot = outboxRoot;

        DreggFiTypes.SpineTipFields memory tip = DreggFiTypes.SpineTipFields({
            height: 1,
            prevTipRoot: GENESIS_TIP,
            tipRoot: bytes32(0),
            outboxRoot: outboxRoot,
            nftRoot: keccak256("nft.root.1"),
            receiptsCommitment: keccak256("receipts.1000"),
            laneVkCommitment: keccak256("lanes.1000"),
            prevAgentStateRoot: GENESIS_AGENT,
            agentStateRoot: keccak256("agent.state.1"),
            payoutsTotal: 0,
            outboxCount: 1000,
            batchCount: 1000
        });
        tip.tipRoot = DreggFiTypes.spineTipRoot(tip);

        vm.prank(ASSERTER);
        bridge.assertSpineTip{value: MIN_ASSERTER_BOND}(tip);

        vm.warp(block.timestamp + CHALLENGE_WINDOW + 1);
        bridge.finalizeSpineTip(tip);

        // 4. Solver settles origin escrow via finalized Spine outbox proof!
        bytes32[] memory proof = new bytes32[](1);
        proof[0] = sibling0;
        // REVIEW_08 H-2: a griefer cannot consume the fill leaf on the bridge. The bridge check is
        // a view, and `finalizeOutboxPayout` refuses any leaf that carries an intent.
        vm.prank(CHALLENGER);
        vm.expectRevert(IDreggFiSpineBridge.NotDirectPayout.selector);
        bridge.finalizeOutboxPayout(claim, 0, proof);
        assertTrue(bridge.verifyCrossChainFillProof(claim, 0, proof));
        assertFalse(bridge.outboxNullifiers(claim.payoutNonce));

        uint256 solverBalBefore = SOLVER_EOA.balance;
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);
        assertEq(SOLVER_EOA.balance - solverBalBefore, 3 ether);
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 0);

        // The escrow status is the only replay guard: the proof still verifies, the escrow is spent.
        assertTrue(bridge.verifyCrossChainFillProof(claim, 0, proof));
        vm.expectRevert(IDreggFiVault.IntentNotOpen.selector);
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);

        // Mutual-exclusion tooth: maker CANNOT also refund on Origin Chain after expiry!
        vm.warp(expiry + FINALITY_GRACE + 10);
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.IntentNotOpen.selector);
        vault.reclaimExpiredCrossChainIntent(terms, "");
    }

    // -------------------------------------------------------------------------
    // 6. Cross-Chain Post-Expiry Origin Refund (Solana Target Unfilled)
    // -------------------------------------------------------------------------

    function test_CrossChainPostExpiryMakerRefundOnOriginChain() public {
        bytes32 solanaPoolScope = keccak256(
            abi.encodePacked("DRGPOOL5/SCOPE/v1", keccak256("sol.prog"), keccak256("sol.gen"), keccak256("sol.pool"))
        );
        uint64 expiry = uint64(block.timestamp + 30 minutes);

        DreggFiTypes.CrossChainCoReceiptTerms memory terms;
        terms.originChainScope = vault.poolScope();
        terms.targetChainScope = solanaPoolScope;
        terms.originNullifier = keccak256("origin.nf.refund.1");
        terms.sellAsset = DreggFiTypes.NATIVE_ASSET;
        terms.sellAmount = 2 ether;
        terms.buyAsset = keccak256("solana.usdc.mint");
        terms.minBuyAmount = 6_000e6;
        terms.receivePrecommit = keccak256("maker.sol.recv");
        terms.ownerRoot = keccak256("maker.owner");
        terms.expiryTimestamp = expiry;
        terms.nonce = keccak256("xc.refund.nonce.1");

        vm.prank(MAKER);
        vault.escrowCrossChainIntent{value: 2 ether}(terms);

        // Direct 1-phase reclaim on an OPEN escrow is unconditionally refused (`RefundNotRequested`, W5_09 C2)!
        vm.warp(expiry + FINALITY_GRACE + 1);
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.RefundNotRequested.selector);
        vault.reclaimExpiredCrossChainIntent(terms, "");

        // Phase-1 request before expiry + finalityGracePeriod MUST revert!
        vm.warp(expiry + FINALITY_GRACE);
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.IntentNotYetExpired.selector);
        vault.requestOriginRefund(terms, "");

        // Phase-1 request after expiry + finalityGracePeriod opens challenge window (status 1 -> 4).
        vm.warp(expiry + FINALITY_GRACE + 1);
        vm.prank(MAKER);
        vault.requestOriginRefund(terms, "");
        uint64 challengeDl = vault.refundDeadlines(DreggFiTypes.crossChainIntentId(terms));
        assertEq(challengeDl, uint64(block.timestamp) + FINALITY_GRACE);

        // Phase-2 finalize during challenge window MUST revert (`RefundChallengeWindowOpen`)!
        vm.warp(challengeDl);
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.RefundChallengeWindowOpen.selector);
        vault.finalizeOriginRefund(terms);

        // Phase-2 finalize strictly after challenge window restores maker balance!
        vm.warp(challengeDl + 1);
        uint256 beforeBal = MAKER.balance;
        vm.prank(MAKER);
        vault.finalizeOriginRefund(terms);
        assertEq(MAKER.balance - beforeBal, 2 ether);
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 0);

        // Double-refund reverts IntentNotOpen.
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.IntentNotOpen.selector);
        vault.finalizeOriginRefund(terms);
    }

    function test_ChainId64BitMaxBoundaryMatchesCanonicalPoolScope() public {
        // W5_08 #4: Vault enforces `CHAINID < 2^64` (no silent high-bit truncation); verify the
        // maximal 64-bit chain ID `type(uint64).max` initializes and matches `poolScope` bit-for-bit!
        // (Foundry's own `vm.chainId` enforces `< 2^64`, and Lean verifies the `>= 2^64` revert.)
        uint256 origChainId = block.chainid;
        vm.chainId(type(uint64).max);
        bytes32 maxPoolId = keccak256("pool.maxchain64");
        IDreggFiVault maxChainVault = IDreggFiVault(_etchLean("DreggFiVault", maxPoolId));
        maxChainVault.initialize(
            maxPoolId,
            address(verifier),
            address(bridge),
            SPEND_VK,
            FILL_VK,
            FINALITY_GRACE
        );
        bytes32 expectedScope = keccak256(
            abi.encodePacked("DRGPOOL5/EVM/SCOPE/v1", type(uint64).max, address(maxChainVault), maxPoolId)
        );
        assertEq(maxChainVault.poolScope(), expectedScope);
        vm.chainId(origChainId);
    }

    function _buildRaceTerms(bytes32 solanaPoolScope, uint64 expiry)
        internal
        view
        returns (DreggFiTypes.CrossChainCoReceiptTerms memory t)
    {
        t.originChainScope = vault.poolScope();
        t.targetChainScope = solanaPoolScope;
        t.originNullifier = keccak256("origin.nf.race.c2");
        t.sellAsset = DreggFiTypes.NATIVE_ASSET;
        t.sellAmount = 3 ether;
        t.buyAsset = keccak256("solana.usdc.mint");
        t.minBuyAmount = 9_000e6;
        t.receivePrecommit = keccak256("maker.sol.recv.c2");
        t.ownerRoot = keccak256("maker.owner");
        t.expiryTimestamp = expiry;
        t.drglinkBusCommitLo = keccak256("bus.lo.c2");
        t.drglinkBusCommitHi = bytes16(keccak256("bus.hi.c2"));
        t.nonce = keccak256("xc.race.nonce.c2");
    }

    function test_CrossChain2PhaseRefundBlockedByInFlightTargetFill() public {
        // W5_09 C2: In-flight pre-expiry target fill arriving during the 2-phase refund challenge
        // window MUST preempt the maker's pending refund and settle the solver!
        bytes32 solanaPoolScope = keccak256(
            abi.encodePacked("DRGPOOL5/SCOPE/v1", keccak256("sol.prog"), keccak256("sol.gen"), keccak256("sol.pool"))
        );
        uint64 expiry = uint64(block.timestamp + 30 minutes);
        DreggFiTypes.CrossChainCoReceiptTerms memory terms = _buildRaceTerms(solanaPoolScope, expiry);

        vm.prank(MAKER);
        bytes32 intentId = vault.escrowCrossChainIntent{value: 3 ether}(terms);
        uint64 fillTs = uint64(block.timestamp + 10 minutes); // pre-expiry!

        // Maker opens Phase-1 refund after expiry + finalityGracePeriod while target fill is still in flight.
        vm.warp(expiry + FINALITY_GRACE + 1);
        vm.prank(MAKER);
        vault.requestOriginRefund(terms, "");
        uint64 challengeDl = vault.refundDeadlines(intentId);

        // Target fill arrives on Spine during the challenge window!
        DreggFiTypes.OutboxPayoutClaim memory claim;
        claim.spineScope = bridge.spineScope();
        claim.targetChainScope = solanaPoolScope;
        claim.intentId = intentId;
        claim.fillKey = DreggFiTypes.crossChainFillKey(intentId, solanaPoolScope);
        claim.asset = DreggFiTypes.NATIVE_ASSET;
        claim.recipient = SOLVER_EOA;
        claim.payoutNonce = keccak256("race.c2.nonce");
        claim.fillTimestamp = fillTs;
        claim.drglinkBusCommitLo = terms.drglinkBusCommitLo;
        claim.drglinkBusCommitHi = terms.drglinkBusCommitHi;
        claim.outboxRoot = DreggFiTypes.merkleNodeHash(DreggFiTypes.outboxLeafHash(claim), bytes32(0));

        {
            DreggFiTypes.SpineTipFields memory tip;
            tip.height = 1;
            tip.prevTipRoot = GENESIS_TIP;
            tip.outboxRoot = claim.outboxRoot;
            tip.nftRoot = keccak256("nft.c2");
            tip.receiptsCommitment = keccak256("rc.c2");
            tip.laneVkCommitment = keccak256("lvk.c2");
            tip.prevAgentStateRoot = GENESIS_AGENT;
            tip.agentStateRoot = keccak256("agent.c2");
            tip.outboxCount = 1;
            tip.batchCount = 1;
            tip.tipRoot = DreggFiTypes.spineTipRoot(tip);
            vm.prank(ASSERTER);
            bridge.assertSpineTip{value: MIN_ASSERTER_BOND}(tip);
            vm.warp(block.timestamp + CHALLENGE_WINDOW + 1);
            bridge.finalizeSpineTip(tip);
        }

        bytes32[] memory proof = new bytes32[](1);
        uint256 solverBefore = SOLVER_EOA.balance;
        // Solver settles cleanly EVEN THOUGH status is REFUND_REQUESTED (4)!
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);
        assertEq(SOLVER_EOA.balance - solverBefore, 3 ether);
        assertEq(vault.vaultLiability(DreggFiTypes.NATIVE_ASSET), 0);

        // Maker's subsequent finalizeOriginRefund after challenge deadline MUST fail!
        vm.warp(challengeDl + 10);
        vm.prank(MAKER);
        vm.expectRevert(IDreggFiVault.IntentNotOpen.selector);
        vault.finalizeOriginRefund(terms);
    }

    // -------------------------------------------------------------------------
    // 6b. Cross-Chain pqtlsn GramPredicateAttestation (Wise/SEPA) + Post-Expiry & Tamper Teeth
    // -------------------------------------------------------------------------

    function test_CrossChainPqtlsnGramPredicateSettlementAndTamperTeeth() public {
        bytes32 pqtlsnScope = keccak256(
            abi.encodePacked("DRGPOOL5/PQTLSN/SCOPE/v1", keccak256("committee.3of5"), keccak256("api.wise.com"))
        );
        uint64 expiry = uint64(block.timestamp + 1 hours);
        bytes32 busLo = keccak256("pqtlsn.gram.commit48.lo");
        bytes16 busHi = bytes16(keccak256("pqtlsn.gram.commit48.hi"));

        DreggFiTypes.CrossChainCoReceiptTerms memory terms = DreggFiTypes.CrossChainCoReceiptTerms({
            originChainScope: vault.poolScope(),
            targetChainScope: pqtlsnScope,
            originNullifier: keccak256("origin.nf.wise.1"),
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            sellAmount: 1 ether,
            buyAsset: keccak256("EUR.SEPA.INSTANT"),
            minBuyAmount: 2_800_00, // EUR 2,800.00
            receivePrecommit: keccak256("maker.iban.commit"),
            ownerRoot: keccak256("maker.owner"),
            targetProceedsCm: bytes32(0),
            expiryTimestamp: expiry,
            drglinkBusCommitLo: busLo,
            drglinkBusCommitHi: busHi,
            nonce: keccak256("wise.nonce.1")
        });

        vm.prank(MAKER);
        bytes32 intentId = vault.escrowCrossChainIntent{value: 1 ether}(terms);
        bytes32 fillKey = DreggFiTypes.crossChainFillKey(intentId, pqtlsnScope);

        // Finalize a Layerless Spine tip committing the pqtlsn GramPredicateAttestation outbox leaf!
        DreggFiTypes.OutboxPayoutClaim memory claim = DreggFiTypes.OutboxPayoutClaim({
            outboxRoot: bytes32(0),
            spineScope: bridge.spineScope(),
            targetChainScope: pqtlsnScope,
            intentId: intentId,
            fillKey: fillKey,
            asset: DreggFiTypes.NATIVE_ASSET,
            recipient: SOLVER_EOA,
            amount: 0,
            payoutNonce: keccak256("wise.payout.nonce.1"),
            fillTimestamp: uint64(block.timestamp + 60),
            drglinkBusCommitLo: busLo,
            drglinkBusCommitHi: busHi
        });
        bytes32 leaf = DreggFiTypes.outboxLeafHash(claim);
        bytes32 sib = keccak256("wise.sibling");
        bytes32 root = DreggFiTypes.merkleNodeHash(leaf, sib);
        claim.outboxRoot = root;

        DreggFiTypes.SpineTipFields memory tip = DreggFiTypes.SpineTipFields({
            height: 1,
            prevTipRoot: GENESIS_TIP,
            tipRoot: bytes32(0),
            outboxRoot: root,
            nftRoot: keccak256("nft.wise.1"),
            receiptsCommitment: keccak256("rcpt.wise.1"),
            laneVkCommitment: keccak256("lanes.wise.1"),
            prevAgentStateRoot: GENESIS_AGENT,
            agentStateRoot: keccak256("agent.wise.1"),
            payoutsTotal: 0,
            outboxCount: 1,
            batchCount: 1000
        });
        tip.tipRoot = DreggFiTypes.spineTipRoot(tip);

        vm.prank(ASSERTER);
        bridge.assertSpineTip{value: MIN_ASSERTER_BOND}(tip);
        vm.warp(block.timestamp + CHALLENGE_WINDOW + 1);
        bridge.finalizeSpineTip(tip);

        bytes32[] memory proof = new bytes32[](1);
        proof[0] = sib;

        // Tooth 1: 1-bit tamper in drglinkBusCommitHi MUST revert InvalidCrossChainClaim!
        claim.drglinkBusCommitHi = bytes16(uint128(busHi) ^ 1);
        vm.expectRevert(IDreggFiVault.InvalidCrossChainClaim.selector);
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);
        claim.drglinkBusCommitHi = busHi;

        // Tooth 2: fillTimestamp > expiry MUST revert InvalidCrossChainClaim!
        uint64 origFillTs = claim.fillTimestamp;
        claim.fillTimestamp = expiry + 1;
        vm.expectRevert(IDreggFiVault.InvalidCrossChainClaim.selector);
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);
        claim.fillTimestamp = origFillTs;

        // Tooth 3: wrong targetChainScope MUST revert InvalidCrossChainClaim!
        claim.targetChainScope = keccak256("wrong.rail");
        vm.expectRevert(IDreggFiVault.InvalidCrossChainClaim.selector);
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);
        claim.targetChainScope = pqtlsnScope;

        // Valid pqtlsn settlement releases 1 ETH to solver!
        uint256 solverBefore = SOLVER_EOA.balance;
        vault.settleOriginEscrowViaSpine(terms, claim, 0, proof);
        assertEq(SOLVER_EOA.balance - solverBefore, 1 ether);
    }

    function test_CrossChainFillAfterExpiryRevertsOnTargetChain() public {
        vm.chainId(8453);
        IDreggFiVault targetVault = _deployVault(keccak256("dreggfi.base.expiry.v1"));
        uint64 expiry = uint64(block.timestamp + 10 minutes);
        DreggFiTypes.CrossChainCoReceiptTerms memory terms = DreggFiTypes.CrossChainCoReceiptTerms({
            originChainScope: vault.poolScope(),
            targetChainScope: targetVault.poolScope(),
            originNullifier: keccak256("origin.nf.late"),
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            sellAmount: 1 ether,
            buyAsset: DreggFiTypes.assetFromToken(address(usdc)),
            minBuyAmount: 3_000e6,
            receivePrecommit: keccak256("recv.late"),
            ownerRoot: keccak256("own.late"),
            targetProceedsCm: bytes32(0),
            expiryTimestamp: expiry,
            drglinkBusCommitLo: bytes32(0),
            drglinkBusCommitHi: bytes16(0),
            nonce: keccak256("late.nonce")
        });

        vm.warp(expiry + 1);
        vm.startPrank(SOLVER_EOA);
        usdc.approve(address(targetVault), 3_000e6);
        vm.expectRevert(IDreggFiVault.OrderExpired.selector);
        targetVault.fillCrossChainIntentOnTarget(terms, 3_000e6, SOLVER_EOA);
        vm.stopPrank();
    }

    // -------------------------------------------------------------------------
    // 7. REVIEW_08 regressions: M-5 reentrant pull, L-226 proceeds-commitment bypass
    // -------------------------------------------------------------------------

    /// @notice M-5: a sender-hook token re-entering `depositErc20` during the pull hits the
    ///         EIP-1153 outer mutex, so liability equals the tokens actually received.
    function test_M5_HookTokenCannotReenterDepositDuringPull() public {
        ReentrantHookToken hook = new ReentrantHookToken();
        bytes32 asset = DreggFiTypes.assetFromToken(address(hook));
        hook.mint(MAKER, 100e18);
        hook.setHook(
            address(vault),
            abi.encodeCall(IDreggFiVault.depositErc20, (address(hook), 50e18, bytes32(uint256(1)), bytes32(0), bytes24(0)))
        );

        vm.startPrank(MAKER);
        hook.approve(address(vault), 100e18);
        vault.depositErc20(address(hook), 100e18, keccak256("own"), bytes32(0), bytes24(keccak256("s")));
        vm.stopPrank();

        assertEq(hook.hookCalls(), 1);
        assertFalse(hook.lastHookOk());
        assertEq(bytes32(hook.lastHookRevert()), bytes32(IDreggFiVault.FlashLockAlreadyOpen.selector));
        assertEq(vault.vaultLiability(asset), 100e18);
        assertEq(hook.balanceOf(address(vault)), 100e18);
        assertEq(vault.nextLeafIndex(), 1);
    }

    /// @notice M-5: the review's trace. While `flashSettleCoReceiptFill` pulls the buy asset, the
    ///         token re-enters settlement for the same lock. The nested settle is rejected and the
    ///         credited liability is exactly the delivered amount (the old code credited it twice).
    function test_M5_HookTokenCannotReenterFlashSettle() public {
        ReentrantHookToken hook = new ReentrantHookToken();
        HookTokenFlashSolver solver = new HookTokenFlashSolver(vault, hook);
        hook.mint(address(solver), 1_000e18);
        bytes32 hookAsset = DreggFiTypes.assetFromToken(address(hook));

        DreggFiTypes.LocalCoReceiptTerms memory terms = DreggFiTypes.LocalCoReceiptTerms({
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            buyAsset: hookAsset,
            totalSell: 1 ether,
            startMinBuy: 500e18,
            endMinBuy: 500e18,
            auctionStart: uint64(block.timestamp),
            auctionEnd: uint64(block.timestamp),
            expiryTimestamp: uint64(block.timestamp + 3600),
            minLot: 1 ether,
            receivePrecommit: keccak256("maker.recv"),
            ownerRoot: keccak256("maker.own"),
            busPortCommit: bytes32(0),
            nonce: keccak256("nonce.hook")
        });
        vm.prank(MAKER);
        (, bytes32 orderCm) = vault.depositEth{value: 1 ether}(
            keccak256("ord.own"), DreggFiTypes.localCoReceiptAppTag(terms), bytes24(keccak256("s3"))
        );
        IDreggFiVault.FlashFillParams memory fp = IDreggFiVault.FlashFillParams({
            poolRoot: vault.currentRoot(),
            nullifier: DreggFiTypes.noteNullifier(keccak256("fk"), orderCm, 0, vault.poolScope()),
            terms: terms,
            remSellBefore: 1 ether,
            soldAmount: 1 ether,
            orderOwnerRoot: keccak256("ord.own"),
            fillTag: keccak256("ft.hook")
        });
        bytes memory proof =
            _makeSingleReceiptProof(FILL_VK, vault.flashFillStatementsRoot(fp, 500e18, address(solver)));
        vault.flashBeginCoReceiptFill(fp, proof, address(solver), "");

        assertEq(hook.hookCalls(), 1);
        assertFalse(hook.lastHookOk());
        assertEq(bytes32(hook.lastHookRevert()), bytes32(IDreggFiVault.FlashLockNotOpen.selector));
        assertEq(vault.vaultLiability(hookAsset), 500e18);
        assertEq(hook.balanceOf(address(vault)), 500e18);
        assertEq(vault.nextLeafIndex(), 2); // order note + one proceeds note
    }

    /// @notice L-226: a non-zero `targetProceedsCm` is enforced for every accepted fill. One wei
    ///         above `minBuyAmount` used to skip the check.
    function test_L226_TargetProceedsCmEnforcedAboveMinBuy() public {
        vm.chainId(8453);
        IDreggFiVault targetVault = _deployVault(keccak256("dreggfi.base.l226.v1"));
        vm.chainId(1);
        DreggFiTypes.CrossChainCoReceiptTerms memory terms = DreggFiTypes.CrossChainCoReceiptTerms({
            originChainScope: vault.poolScope(),
            targetChainScope: targetVault.poolScope(),
            originNullifier: keccak256("origin.nf.l226"),
            sellAsset: DreggFiTypes.NATIVE_ASSET,
            sellAmount: 1 ether,
            buyAsset: DreggFiTypes.assetFromToken(address(usdc)),
            minBuyAmount: 3_000e6,
            receivePrecommit: keccak256("recv.l226"),
            ownerRoot: keccak256("own.l226"),
            targetProceedsCm: keccak256("maker.pinned.proceeds.cm"),
            expiryTimestamp: uint64(block.timestamp + 10 minutes),
            drglinkBusCommitLo: bytes32(0),
            drglinkBusCommitHi: bytes16(0),
            nonce: keccak256("l226.nonce")
        });

        vm.startPrank(SOLVER_EOA);
        usdc.approve(address(targetVault), 10_000e6);
        vm.expectRevert(IDreggFiVault.ProceedsCommitmentMismatch.selector);
        targetVault.fillCrossChainIntentOnTarget(terms, 3_000e6 + 1, SOLVER_EOA);
        vm.expectRevert(IDreggFiVault.ProceedsCommitmentMismatch.selector);
        targetVault.fillCrossChainIntentOnTarget(terms, 3_000e6, SOLVER_EOA);
        vm.stopPrank();
        assertEq(targetVault.nextLeafIndex(), 0);
        assertEq(usdc.balanceOf(address(targetVault)), 0);
    }

    // -------------------------------------------------------------------------
    // 8. Bit-Exact Cross-Language Parity Test Vector (Shared with Rust interchain.rs!)
    // -------------------------------------------------------------------------

    function test_CrossLanguageCanonicalHashParity() public pure {
        bytes32 poolId = bytes32(uint256(0x01020304));
        address vaultAddr = address(0x1111111111111111111111111111111111111111);
        bytes32 scope = DreggFiTypes.evmPoolScope(8453, vaultAddr, poolId);
        bytes32 cm = DreggFiTypes.noteCommitment(
            bytes32(uint256(0xAA)),
            1_000_000,
            bytes32(uint256(0xBB)),
            bytes32(uint256(0xCC)),
            bytes24(uint192(0xDD))
        );
        bytes32 qn = DreggFiTypes.quadNodeHash(cm, bytes32(0), bytes32(0), bytes32(0));
        bytes32 nf = DreggFiTypes.noteNullifier(bytes32(uint256(0xEE)), cm, 42, scope);
        bytes24 pSalt = DreggFiTypes.deriveProceedsSalt(bytes32(uint256(0x55)), nf, scope);
        bytes24 rSalt = DreggFiTypes.deriveRemainderSalt(nf, 500_000, scope);

        assertEq(scope, bytes32(0xd8cd5fc91d394c15975661f0ef90187a4f60e1f8268e02c2a8ebccb93b38846b));
        assertEq(cm, bytes32(0x5d98435e7f9e0a7daaefd610c4c72af2668e4c2d731202136934e96a5c70e5fe));
        assertEq(qn, bytes32(0x958aedb28f1017f62e7cb50e3df80b1124d354f90660569e6eeca36b9c0d8b3e));
        assertEq(nf, bytes32(0x085cb5302ebc5b13a2f0c03d37e5edae50c2e1aa72683cbddf79b1615dadd810));
        assertEq(bytes32(pSalt), bytes32(bytes24(0x3cf6a5d7da07060eafc3c0717cfe2647967223a312fac8b2)));
        assertEq(bytes32(rSalt), bytes32(bytes24(0x4dae46d35d79e42ca1f7a6981ba8096b2db540b8c1d95044)));
    }
}
