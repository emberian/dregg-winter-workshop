// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

interface OrderToken {
    function transfer(address, uint256) external returns (bool);
    function transferFrom(address, address, uint256) external returns (bool);
    function balanceOf(address) external view returns (uint256);
}

interface RecordGate {
    function known(bytes32) external view returns (bool);
}

/// Only use allowlisted, exact-transfer tokens. The balance check also
/// excludes a transfer that returns true but charges the recipient a tax.
library ExactPayment {
    function pay(OrderToken token, address from, address to, uint256 amount) internal {
        require(to != address(0) && to != from && amount > 0);
        uint256 before = token.balanceOf(to);
        require(from == address(this) ? token.transfer(to, amount) : token.transferFrom(from, to, amount));
        require(token.balanceOf(to) == before + amount);
    }
}

/// Payments for lamports that are locked on Solana. No keys, balances or
/// administrator. A payment that reverts leaves no receipt.
contract OrderDelivery {
    /// Pay an order whose lamports are locked on Solana. Anybody may, once and
    /// until the deadline. The receipt is under exactly these terms, so another
    /// payment cannot take its place, and it holds who has the lamports there.
    /// After the deadline a slot that is empty stays empty: that gives them back.
    function deliver(bytes32 order, address token, address payable recipient, uint256 amount, uint64 deadline, bytes32 claimant)
        external
        payable
    {
        require(block.timestamp <= deadline && claimant != 0);
        require(recipient != address(0) && recipient != msg.sender && recipient != address(this) && amount != 0);
        bytes32 key = keccak256(abi.encode(order, token, recipient, amount, deadline));
        assembly {
            if sload(key) { revert(0, 0) }
            sstore(key, claimant)
        }
        if (token == address(0)) {
            require(msg.value == amount);
            (bool sent,) = recipient.call{value: amount}("");
            require(sent);
        } else {
            require(msg.value == 0);
            ExactPayment.pay(OrderToken(token), msg.sender, recipient, amount);
        }
    }
}

/// Companion of the native OrderEscrow. Same packed fund and settle calls,
/// order slot, invoice and Solana record. The immutable token and this
/// contract's own address are in the origin, separating its unit from ETH.
/// Amounts are token base units. The maker approves this escrow before fund.
contract TokenOrderEscrow {
    OrderToken public immutable token;
    RecordGate public immutable gate;
    bytes32 public immutable origin;
    bytes32 public immutable target;
    bytes32 public immutable program;
    bytes32 public immutable genesis;

    uint64 public immutable refundDelay;
    uint64 public immutable gateExpiry;

    constructor(OrderToken asset, RecordGate records, bytes32 owner, bytes32 cluster, bytes32 vault,
                uint64 delay, uint64 stop) {
        require(address(asset).code.length > 0 && address(records).code.length > 0);
        require(delay > 0 && block.timestamp + delay < stop);
        (bool ok, bytes memory window) = address(records).staticcall(abi.encodeWithSignature("epochWindow()"));
        if (stop == type(uint64).max) {
            // Explicit authority-gate profile. WhirOrderGate answers an unknown
            // selector with exactly InvalidInput(). Never infer a window on failure.
            require(delay == 3600 && !ok && window.length == 4 && bytes4(window) == bytes4(keccak256("InvalidInput()")));
        } else {
            require(ok && window.length == 64 && keccak256(window) == keccak256(abi.encode(delay, stop)));
        }
        refundDelay = delay;
        gateExpiry = stop;
        token = asset;
        gate = records;
        program = owner;
        genesis = cluster;
        target = keccak256(abi.encodePacked("DRGPOOL5/SCOPE/v1", owner, cluster, vault));
        origin = keccak256(abi.encodePacked("DRGXC/TOKEN/v1", block.chainid, address(this), address(records), address(asset)));
    }

    function fund() external {
        bytes calldata b = msg.data;
        require(b.length == 394 && bytes14(b[4:18]) == "DRGXC/TERMS/v1");
        require(bytes32(b[18:50]) == origin && bytes32(b[50:82]) == target);
        require(bytes32(b[82:114]) != 0 && bytes32(b[114:146]) == 0 && bytes32(b[162:194]) == 0);
        uint128 amount = uint128(bytes16(b[146:162]));
        uint128 lamports = uint128(bytes16(b[194:210]));
        require(lamports > 0 && lamports <= type(uint64).max);
        require(bytes32(b[210:242]) != 0 && bytes32(b[210:242]) == bytes32(b[274:306]));
        require(uint256(bytes32(b[242:274])) == uint160(msg.sender));
        uint64 expiry = uint64(bytes8(b[306:314]));
        require(expiry > block.timestamp && bytes32(b[362:394]) != 0);
        require(uint256(expiry) + refundDelay < gateExpiry);
        bytes32 id = keccak256(b[4:394]);
        assembly {
            if sload(id) { revert(0, 0) }
            sstore(id, 1)
        }
        ExactPayment.pay(token, msg.sender, address(this), amount);
    }

    // Both routes spend the same funded word. Reverting payments roll back the close.
    function _close(bytes32 id) private {
        assembly {
            if iszero(eq(sload(id), 1)) { revert(0, 0) }
            sstore(id, 2)
        }
    }

    function settle() external {
        bytes calldata b = msg.data;
        require(b.length == 610 && bytes19(b[394:413]) == "JSP2REV1/ACCOUNT/v1");
        require(bytes32(b[413:445]) == program && bytes32(b[445:477]) == genesis);
        bytes32 id = keccak256(b[4:394]);
        require(bytes8(b[509:517]) == "JSP2REV1" && bytes32(b[517:549]) == id);
        _close(id);
        require(gate.known(keccak256(b[394:610])));
        bool filled = uint64(bytes8(b[550:558])) <= uint64(bytes8(b[306:314]));
        require(uint8(b[549]) == (filled ? 1 : 2));
        address to = filled ? address(bytes20(b[590:610])) : address(bytes20(b[254:274]));
        ExactPayment.pay(token, address(this), to, uint128(bytes16(b[146:162])));
    }

    /// Append the exact 390 bytes following fund(). A courier can pay gas,
    /// while the maker in the funded terms always receives the tokens.
    function refund() external {
        bytes calldata b = msg.data;
        require(b.length == 394 && bytes14(b[4:18]) == "DRGXC/TERMS/v1");
        require(block.timestamp > uint256(uint64(bytes8(b[306:314]))) + refundDelay);
        _close(keccak256(b[4:394]));
        ExactPayment.pay(token, address(this), address(bytes20(b[254:274])), uint128(bytes16(b[146:162])));
    }
}
