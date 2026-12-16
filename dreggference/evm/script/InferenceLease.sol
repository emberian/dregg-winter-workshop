// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

interface ILeaseP12 {
    function keccakP12(uint256[25] calldata state) external view returns (uint256[25] memory);
}

/// Experimental public-ETH settlement for the confidential buyer's DTIK0001
/// wire. A tick authorizes payment. Only the buyer checks the inference.
/// Addresses, timing, deposits, redeemed ticks and refunds are public.
contract InferenceLease {
    ILeaseP12 public immutable p12;
    address public immutable worker;
    bytes32 public immutable workerOwner;
    bytes32 public immutable modelSha256;
    uint256 public immutable weiPerTick;

    struct Lease {
        address payer;
        uint64 maxTicks;
        uint64 expiry;
        bytes32 scope;
        bytes32 payRoot;
        uint64 paidTicks;
        bool closed;
        bool refunded;
    }

    mapping(bytes32 => Lease) public leases;

    event Opened(bytes32 indexed channel, address indexed payer, uint64 maxTicks, uint64 expiry);
    event Collected(bytes32 indexed channel, uint64 tick, uint256 amount);
    event Refunded(bytes32 indexed channel, uint256 amount);

    constructor(ILeaseP12 kernel, address operator, bytes32 owner, bytes32 model, uint256 price) {
        // Lean-emitted Zku1SemVmVerifier.bin, used solely for Keccak-p[1600,12].
        require(address(kernel).codehash == 0x85ebc83ab3f0120f07335bee6314ba852ffbfefc3971dfde7eea04f5d84fdbc3);
        require(operator != address(0) && owner != 0 && model != 0 && price != 0 && price <= type(uint256).max / 16);
        p12 = kernel;
        worker = operator;
        workerOwner = owner;
        modelSha256 = model;
        weiPerTick = price;
    }

    /// nonce is SHA256 of a fresh admission secret. Give the secret only to
    /// the worker, which independently checks scope before reserving compute.
    function open(bytes32 nonce, bytes32 payRoot, uint64 maxTicks, uint64 expiry)
        external
        payable
        returns (bytes32 channel)
    {
        require(nonce != 0 && payRoot != 0 && expiry > block.timestamp && msg.sender != worker);
        require(maxTicks >= 4 && maxTicks <= 16 && maxTicks % 4 == 0 && msg.value == maxTicks * weiPerTick);
        bytes32 scope = keccak256(
            abi.encode(
                bytes32("DRGFI/ETH/DTIK/v1"),
                block.chainid,
                address(this),
                msg.sender,
                worker,
                workerOwner,
                modelSha256,
                nonce,
                weiPerTick
            )
        );
        channel = keccak256(abi.encode(scope, payRoot));
        require(leases[channel].payer == address(0));
        leases[channel] = Lease(msg.sender, maxTicks, expiry, scope, payRoot, 0, false, false);
        emit Opened(channel, msg.sender, maxTicks, expiry);
    }

    /// As in QuarterQueries, swap a single u64 lane between wire bytes and
    /// Keccak's little-endian lane value. Ignore all higher bits.
    function swap(uint256 x) private pure returns (uint256) {
        x = ((x & 0xff00ff00ff00ff) << 8) | ((x >> 8) & 0xff00ff00ff00ff);
        x = ((x & 0xffff0000ffff) << 16) | ((x >> 16) & 0xffff0000ffff);
        return ((x & 0xffffffff) << 32) | (x >> 32);
    }

    // All three inputs are one TurboSHAKE256 block with domain 0x1f.
    function hash(bytes memory input) private view returns (bytes32) {
        require(input.length < 135);
        uint256[25] memory state;
        for (uint256 i; i < input.length; ++i) {
            state[i / 8] |= uint256(uint8(input[i])) << (8 * (i % 8));
        }
        state[input.length / 8] |= uint256(0x1f) << (8 * (input.length % 8));
        state[16] |= 1 << 63;
        state = p12.keccakP12(state);
        return bytes32((swap(state[0]) << 192) | (swap(state[1]) << 128) | (swap(state[2]) << 64) | swap(state[3]));
    }

    function checkVoucher(bytes32 channel, bytes calldata voucher) public view returns (uint64 tick) {
        Lease storage l = leases[channel];
        require(!l.closed && block.timestamp < l.expiry);
        require(voucher.length == 108 && bytes8(voucher[:8]) == bytes8("DTIK0001"));
        require(bytes32(voucher[40:72]) == l.scope);
        tick = uint64(swap(uint32(bytes4(voucher[72:76]))) >> 32);
        require(tick != 0 && tick <= l.maxTicks);

        // DRGPWDOM/1 uses three little-endian u64 fields. Price is one unit
        // per tick. Both the unit's wei value and the ETH refund address are
        // bound inside scope, used as the refund owner in the hash chain.
        bytes32 domain = hash(
            abi.encodePacked(
                "DRGPWDOM/1", uint64(swap(l.maxTicks)), uint64(swap(1)), uint64(swap(l.expiry)), workerOwner, l.scope
            )
        );
        require(bytes32(voucher[8:40]) == hash(abi.encodePacked("DRGPAYW/v1", l.payRoot, domain)));
        bytes32 word = bytes32(voucher[76:]);
        for (uint64 i; i < tick; ++i) {
            word = hash(abi.encodePacked("DRGPW12", hex"01", domain, word));
        }
        require(word == l.payRoot);
    }

    /// Worker-only terminal settlement. A payer who knows every preimage
    /// cannot front-run the worker with a smaller claim. Pull the refund
    /// separately so an uncooperative payer cannot block collection.
    function collect(bytes32 channel, bytes calldata voucher) external {
        require(msg.sender == worker);
        uint64 tick = checkVoucher(channel, voucher);
        Lease storage l = leases[channel];
        l.closed = true;
        l.paidTicks = tick;
        uint256 amount = tick * weiPerTick;
        emit Collected(channel, tick, amount);
        (bool ok,) = payable(worker).call{value: amount}("");
        require(ok);
    }

    /// Permissionless, fixed destination. At the exact expiry the refund
    /// becomes available and the worker can no longer make a claim.
    function refund(bytes32 channel) external {
        Lease storage l = leases[channel];
        require((l.closed || block.timestamp >= l.expiry) && !l.refunded && l.paidTicks < l.maxTicks);
        l.closed = true;
        l.refunded = true;
        uint256 amount = (l.maxTicks - l.paidTicks) * weiPerTick;
        emit Refunded(channel, amount);
        (bool ok,) = payable(l.payer).call{value: amount}("");
        require(ok);
    }
}
