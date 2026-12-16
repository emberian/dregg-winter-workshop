// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.30;

/// Agave 4.5 extraction for an independently authenticated valid BlockId.
/// Narrow profile shared with consensus/research/bank/footer.py. One FEC
/// set for the footer and one for the last tick. The terminal component
/// layouts and the rest of the block rely on validity under fork rules.
/// The caller must pin the network, slot, shred version and full BlockId.
contract BankFooter {
    function _le(uint256 x) private pure returns (uint64) {
        x = ((x & 0x00ff00ff00ff00ff) << 8) | ((x >> 8) & 0x00ff00ff00ff00ff);
        x = ((x & 0x0000ffff0000ffff) << 16) | ((x >> 16) & 0x0000ffff0000ffff);
        return uint64((x << 32) | (x >> 32));
    }

    function _u64(bytes calldata b, uint256 i) private pure returns (uint64) {
        return _le(uint64(bytes8(b[i:i+8])));
    }

    function _u32(bytes calldata b, uint256 i) private pure returns (uint32) {
        return uint32(_le(uint256(uint32(bytes4(b[i:i+4]))) << 32));
    }

    function _u16(bytes calldata b, uint256 i) private pure returns (uint16) {
        return uint16(_le(uint256(uint16(bytes2(b[i:i+2]))) << 48));
    }

    // On both levels Agave commits only the high 20 bytes of each child.
    function _pair(bytes32 left, bytes32 right) private pure returns (bytes32) {
        return sha256(abi.encodePacked(hex"01", "SOLANA_MERKLE_SHREDS_NODE", bytes20(left), bytes20(right)));
    }

    function _packet(
        bytes calldata b, uint256 at, uint64 slot, uint16 version, uint256 index, uint8 completion
    ) private pure returns (bytes32 node, uint256 next) {
        uint8 variant = uint8(b[at]);
        require(variant == 0x96 || variant == 0xb6);
        require(_u64(b, at+1) == slot && _u32(b, at+9) == index);
        require(_u16(b, at+13) == version && _u32(b, at+15) == (index & ~uint256(31)));
        uint256 offset = _u16(b, at+19);
        require(offset > 0 && offset <= slot && uint8(b[at+21]) & 0xc0 == completion);

        uint256 capacity = variant == 0x96 ? 963 : 899;
        uint256 length = _u16(b, at+22) - 88;
        require(length <= capacity);
        uint256 end = at + 24 + length;
        next = end + 152;
        require(next <= b.length);
        // Omit both signatures, restore only the compacted zero padding.
        node = sha256(abi.encodePacked(hex"00", "SOLANA_MERKLE_SHREDS_LEAF",
            b[at:end], new bytes(capacity-length), b[end:end+32]));
        uint256 path = index & 31;
        for (uint256 i = end + 32; i < next; i += 20) {
            bytes32 sibling = bytes32(bytes20(b[i:i+20]));
            node = path & 1 == 0 ? _pair(node,sibling) : _pair(sibling,node);
            path >>= 1;
        }
    }

    /// opening = LE64(parent slot) || parent ID || LE32(FEC count) ||
    /// (count-3) 20-byte FEC prefixes || five (24-byte header, body,
    /// 32-byte chained root, six 20-byte siblings) tuples.
    function verify(bytes32 blockId, uint64 slot, uint16 version, bytes calldata opening)
        external pure returns (bytes32 bank, bytes32 lastTick, uint64 frozenSeconds)
    {
        require(_u64(opening,0) < slot);
        uint256 count = _u32(opening,40);
        require(count >= 3 && count <= (1 << 27));
        uint256 prefix = count-3;
        require(opening.length >= 44 + prefix*20 + 5*176 + 58 + 56);

        bytes32[] memory roots = new bytes32[](count+1);
        uint256 at = 44;
        for (uint256 i; i < prefix; ++i) {
            roots[i] = bytes32(bytes20(opening[at:at+20]));
            at += 20;
        }
        uint256 start = (count-2)*32;
        (roots[prefix], at) = _packet(opening, at, slot, version, start-1, 0x40);

        uint256 body = at + 24;
        (roots[prefix+1], at) = _packet(opening, at, slot, version, start, 0);
        uint256 length = at - 152 - body;
        require(length >= 58 && bytes11(opening[body:body+11]) == hex"0000000000000000010000");
        require(_u16(opening,body+11) == length-13 && opening[body+13] == 0x01);
        bank = bytes32(opening[body+14:body+46]);
        frozenSeconds = _u64(opening,body+46) / 1_000_000_000;

        bytes32 check;
        (check, at) = _packet(opening, at, slot, version, start+31, 0x40);
        require(check == roots[prefix+1]);
        body = at + 24;
        (roots[prefix+2], at) = _packet(opening, at, slot, version, start+32, 0);
        require(at == body + 56 + 152 && _u64(opening,body) == 1 && _u64(opening,body+8) == 1);
        require(_u64(opening,body+48) == 0);
        lastTick = bytes32(opening[body+16:body+48]);
        (check, at) = _packet(opening, at, slot, version, start+63, 0xc0);
        require(check == roots[prefix+2] && at == opening.length);
        roots[count] = sha256(opening[:44]);

        uint256 n = roots.length;
        while (n > 1) {
            for (uint256 i; i < n; i += 2) {
                roots[i/2] = _pair(roots[i], roots[i+1 < n ? i+1 : i]);
            }
            n = (n+1)/2;
        }
        require(roots[0] == blockId);
    }
}
