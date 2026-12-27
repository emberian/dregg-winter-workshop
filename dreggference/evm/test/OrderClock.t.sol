// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {OrderToken, RecordGate, TokenOrderEscrow} from "../src/CrosschainOrders.sol";
import {MockERC20, TestBase} from "./DreggFiTestHelpers.sol";

contract AuthorityGateFixture is RecordGate {
    error InvalidInput();
    RecordGate immutable records;
    constructor(RecordGate source) { records = source; }
    function known(bytes32 leaf) external view returns (bool) { return records.known(leaf); }
    fallback() external { revert InvalidInput(); }
}

contract OrderClockTest is TestBase, RecordGate {
    TokenOrderEscrow escrow;
    MockERC20 token;
    bytes32 expected;
    address constant MAKER = address(0xa11);
    address constant SOLVER = address(0xb22);
    uint64 constant LAST = 1700000000;
    bytes32 constant PROGRAM = bytes32(uint256(3));
    bytes32 constant GENESIS = bytes32(uint256(4));

    function epochWindow() external pure returns (uint64, uint64) {
        return (3600, LAST + 86400);
    }

    function known(bytes32 leaf) external view returns (bool) {
        require(expected != 0);
        return leaf == expected;
    }

    function setUp() public {
        vm.warp(LAST - 1);
        token = new MockERC20("Exact", "X", 6);
        escrow = new TokenOrderEscrow(OrderToken(address(token)), this, PROGRAM, GENESIS, bytes32(uint256(5)), 3600, LAST + 86400);
        token.mint(MAKER, 100);
        vm.prank(MAKER);
        token.approve(address(escrow), 100);
    }

    function terms(uint128 amount, address maker, uint64 expiry) internal view returns (bytes memory) {
        return abi.encodePacked("DRGXC/TERMS/v1", escrow.origin(), escrow.target(), uint256(1), uint256(0),
            amount, uint256(0), uint128(7), uint256(8), uint256(uint160(maker)), uint256(8),
            expiry, uint128(0), uint256(0), uint256(9));
    }

    function send(bytes4 selector, bytes memory body) internal returns (bool ok) {
        (ok,) = address(escrow).call(bytes.concat(selector, body));
    }

    function fund() internal returns (bytes memory t) {
        t = terms(50, MAKER, LAST);
        assertEq(t.length, 390);
        vm.prank(MAKER);
        assertTrue(send(escrow.fund.selector, t));
        assertEq(token.balanceOf(address(escrow)), 50);
    }

    function filled(bytes memory t) internal returns (bytes memory) {
        bytes memory record = abi.encodePacked("JSP2REV1/ACCOUNT/v1", PROGRAM, GENESIS, uint256(6),
            "JSP2REV1", keccak256(t), uint8(1), LAST, uint256(10), SOLVER);
        expected = keccak256(record);
        return bytes.concat(t, record);
    }

    function test_legacyRecordPayments() public {
        escrow = new TokenOrderEscrow(OrderToken(address(token)), new AuthorityGateFixture(this),
            PROGRAM, GENESIS, bytes32(uint256(5)), 3600, type(uint64).max);
        vm.prank(MAKER);
        token.approve(address(escrow), 100);
        bytes memory t = fund();
        bytes memory u = terms(40, MAKER, LAST);
        vm.prank(MAKER);
        assertTrue(send(escrow.fund.selector, u));
        vm.warp(LAST + 3600);
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        assertTrue(send(escrow.settle.selector, filled(t)));
        assertFalse(send(escrow.settle.selector, filled(t)));
        bytes memory record = abi.encodePacked("JSP2REV1/ACCOUNT/v1", PROGRAM, GENESIS, uint256(7),
            "JSP2REV1", keccak256(u), uint8(2), uint64(LAST + 1), uint256(0), address(0));
        expected = keccak256(record);
        assertTrue(send(escrow.settle.selector, bytes.concat(u, record)));
        assertEq(token.balanceOf(MAKER), 50);
        assertEq(token.balanceOf(SOLVER), 50);
        assertEq(token.balanceOf(address(escrow)), 0);
    }

    function test_explicitAuthorityClock() public {
        escrow = new TokenOrderEscrow(OrderToken(address(token)), new AuthorityGateFixture(this),
            PROGRAM, GENESIS, bytes32(uint256(5)), 3600, type(uint64).max);
        vm.prank(MAKER);
        token.approve(address(escrow), 100);
        bytes memory t = fund();
        vm.warp(LAST + 3601);
        assertTrue(send(TokenOrderEscrow.refund.selector, t));
        assertEq(token.balanceOf(MAKER), 100);
        assertFalse(send(escrow.settle.selector, filled(t)));
    }

    function test_clockMustMatchGate() public {
        try new TokenOrderEscrow(OrderToken(address(token)), this, PROGRAM, GENESIS, bytes32(uint256(5)), 3600, type(uint64).max) {
            revert("real epoch ignored");
        } catch {}
        try new TokenOrderEscrow(OrderToken(address(token)), new AuthorityGateFixture(this), PROGRAM, GENESIS, bytes32(uint256(5)), 3600, LAST + 86400) {
            revert("absent window accepted");
        } catch {}
        try new TokenOrderEscrow(OrderToken(address(token)), this, PROGRAM, GENESIS, bytes32(uint256(5)), 3601, LAST + 86400) {
            revert("mismatched grace accepted");
        } catch {}
        try new TokenOrderEscrow(OrderToken(address(token)), this, PROGRAM, GENESIS, bytes32(uint256(5)), 3600, LAST + 86401) {
            revert("mismatched gate stop accepted");
        } catch {}
    }

    function test_refundWithoutGate() public {
        bytes memory t = fund();
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        vm.warp(LAST);
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        vm.warp(LAST + 3600);
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        vm.warp(LAST + 3601);
        assertFalse(send(TokenOrderEscrow.refund.selector, terms(51, MAKER, LAST)));
        assertFalse(send(TokenOrderEscrow.refund.selector, terms(50, SOLVER, LAST)));
        assertFalse(send(TokenOrderEscrow.refund.selector, terms(50, MAKER, LAST - 1)));
        assertFalse(send(TokenOrderEscrow.refund.selector, bytes.concat(t, hex"00")));
        assertTrue(send(TokenOrderEscrow.refund.selector, t));
        assertEq(token.balanceOf(MAKER), 100);
        assertEq(token.balanceOf(address(escrow)), 0);
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        assertFalse(send(escrow.settle.selector, filled(t)));
    }

    function test_lastSecondSettlement() public {
        bytes memory t = fund();
        vm.warp(LAST);
        assertTrue(send(escrow.settle.selector, filled(t)));
        vm.warp(LAST + 1);
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        assertEq(token.balanceOf(SOLVER), 50);
        assertEq(token.balanceOf(MAKER), 50);
    }

    function test_settlementAfterFillDeadline() public {
        bytes memory t = fund();
        vm.warp(LAST + 3500);
        assertTrue(send(escrow.settle.selector, filled(t)));
        assertEq(token.balanceOf(SOLVER), 50);
    }

    function test_firstClosureWinsAfterRefundOpens() public {
        bytes memory t = fund();
        vm.warp(LAST + 3601);
        assertTrue(send(escrow.settle.selector, filled(t)));
        assertFalse(send(TokenOrderEscrow.refund.selector, t));
        assertEq(token.balanceOf(SOLVER), 50);
    }

    function test_fundingMustFitEpoch() public {
        bytes memory t = terms(50, MAKER, LAST + 86400 - 3600);
        vm.prank(MAKER);
        assertFalse(send(escrow.fund.selector, t));
        assertEq(token.balanceOf(MAKER), 100);
    }
}
