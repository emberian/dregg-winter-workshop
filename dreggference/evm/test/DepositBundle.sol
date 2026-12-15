// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {IDreggFiVault} from "../src/DreggFiTypes.sol";

/// Single-payer benchmark for scripts/deposit_gas.py. Publish every nonempty
/// payment, even a single note. No escrow, queue, or waiting for other users.
contract DepositBundle {
    struct Item {
        bytes32 owner;
        bytes24 salt;
        uint128 amount;
    }

    function bundle(IDreggFiVault vault, Item[] calldata items) external payable {
        require(items.length > 0);
        uint256 total;
        for (uint256 i; i < items.length; ++i) {
            Item calldata e = items[i];
            total += e.amount;
            vault.depositEth{value: e.amount}(e.owner, bytes32(0), e.salt);
        }
        require(total == msg.value);
        vault.commitRoot();
    }
}
