// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {OrderDelivery} from "../src/CrosschainOrders.sol";
import {MockERC20, TestBase} from "./DreggFiTestHelpers.sol";

/// The receipt that settles an order of Solana's ledger (panzk-zkvm `reverse_order.rs`, Lean `ReverseOrder`).
contract OrderDeliveryTest is TestBase {
    OrderDelivery internal delivery;
    MockERC20 internal token;

    bytes32 internal constant ORDER = bytes32(uint256(0x11));
    bytes32 internal constant CLAIMANT = bytes32(uint256(0x77));
    address payable internal constant USER = payable(address(0xbeef));
    uint64 internal constant LAST = 1_000;

    function setUp() public {
        delivery = new OrderDelivery();
        token = new MockERC20("Test", "T", 6);
        token.mint(address(this), 100);
        token.approve(address(delivery), 100);
        vm.deal(address(this), 100);
        vm.warp(LAST);
    }

    function slotOf(address asset, uint256 amount, uint64 last) internal pure returns (bytes32) {
        return keccak256(abi.encode(ORDER, asset, USER, amount, last));
    }

    function receipt(address asset, uint256 amount, uint64 last) internal view returns (bytes32 word) {
        // The contract has no getter: whoever settles reads the slot by its storage proof.
        return Load(address(vm)).load(address(delivery), slotOf(asset, amount, last));
    }

    function tryPay(uint256 value, address asset, address payable to, uint256 amount, uint64 last, bytes32 claimant)
        internal
        returns (bool ok)
    {
        (ok,) = address(delivery).call{value: value}(
            abi.encodeCall(OrderDelivery.deliver, (ORDER, asset, to, amount, last, claimant))
        );
    }

    function test_a_payment_in_the_last_second_leaves_its_receipt() public {
        assertTrue(tryPay(7, address(0), USER, 7, LAST, CLAIMANT));
        assertEq(USER.balance, 7);
        assertEq(receipt(address(0), 7, LAST), CLAIMANT);
    }

    function test_no_payment_after_the_last_time() public {
        vm.warp(LAST + 1);
        assertFalse(tryPay(7, address(0), USER, 7, LAST, CLAIMANT));
        assertEq(receipt(address(0), 7, LAST), bytes32(0));
        assertEq(USER.balance, 0);
    }

    function test_one_payment_has_the_receipt() public {
        assertTrue(tryPay(7, address(0), USER, 7, LAST, CLAIMANT));
        assertFalse(tryPay(7, address(0), USER, 7, LAST, bytes32(uint256(0x78))));
        assertEq(receipt(address(0), 7, LAST), CLAIMANT);
        assertEq(USER.balance, 7);
    }

    /// Whoever pays less, or somebody else, or under another time has a receipt of that, and the order's place stays free.
    function test_another_payment_cannot_take_the_place() public {
        assertTrue(tryPay(1, address(0), USER, 1, LAST, CLAIMANT));
        assertTrue(tryPay(7, address(0), payable(address(0xcafe)), 7, LAST, CLAIMANT));
        assertTrue(tryPay(7, address(0), USER, 7, LAST + 1, CLAIMANT));
        assertTrue(tryPay(0, address(token), USER, 7, LAST, CLAIMANT));
        assertEq(receipt(address(0), 7, LAST), bytes32(0));
        assertTrue(tryPay(7, address(0), USER, 7, LAST, CLAIMANT));
    }

    function test_what_is_refused_leaves_nothing() public {
        assertFalse(tryPay(6, address(0), USER, 7, LAST, CLAIMANT));
        assertFalse(tryPay(7, address(0), USER, 7, LAST, bytes32(0)));
        assertFalse(tryPay(0, address(0), USER, 0, LAST, CLAIMANT));
        assertFalse(tryPay(7, address(0), payable(address(this)), 7, LAST, CLAIMANT));
        assertFalse(tryPay(7, address(0), payable(address(delivery)), 7, LAST, CLAIMANT));
        assertFalse(tryPay(1, address(token), USER, 7, LAST, CLAIMANT));
        assertFalse(tryPay(0, address(token), USER, 101, LAST, CLAIMANT));
        assertEq(receipt(address(0), 7, LAST), bytes32(0));
        assertEq(receipt(address(token), 101, LAST), bytes32(0));
    }

    function test_a_token_payment() public {
        assertTrue(tryPay(0, address(token), USER, 40, LAST, CLAIMANT));
        assertEq(token.balanceOf(USER), 40);
        assertEq(token.balanceOf(address(this)), 60);
        assertEq(receipt(address(token), 40, LAST), CLAIMANT);
    }
}

interface Load {
    function load(address target, bytes32 slot) external view returns (bytes32);
}
