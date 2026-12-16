// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.30;

/// Agave 4.5 local epoch-zero FinalizeFast under one pre-enrolled validator.
/// The independently selected authority has the entire positive stake, with
/// possession checked by genesis setup. Never use for committee succession.
contract FastCert {
    bytes2 public immutable shredVersionLE;
    bytes32 private immutable x0;
    bytes32 private immutable x1;
    bytes32 private immutable y0;
    bytes32 private immutable y1;

    bytes private constant NEG_G1 = hex"0000000000000000000000000000000017f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb00000000000000000000000000000000114d1d6855d545a8aa7d76c8cf2e21f267816aef1db507c96655b9d5caac42364e6f38ba0ecb751bad54dcd6b939c2ca";
    bytes private constant PRIME = hex"1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab";
    // solana-bls-signatures 4.0.2 HASH_TO_POINT_DST followed by its u8 length.
    bytes private constant DST_PRIME = "BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_\x2b";

    constructor(bytes memory trustedKey) {
        require(trustedKey.length == 130);
        shredVersionLE = bytes2(trustedKey);
        bytes32 a;
        bytes32 b;
        bytes32 c;
        bytes32 d;
        assembly ("memory-safe") {
            a := mload(add(trustedKey,34))
            b := mload(add(trustedKey,66))
            c := mload(add(trustedKey,98))
            d := mload(add(trustedKey,130))
        }
        require(a | b | c | d != bytes32(0));
        x0 = a;
        x1 = b;
        y0 = c;
        y1 = d;
    }

    function _le(uint64 x) private pure returns (uint64) {
        x = ((x & 0xff00ff00ff00ff00) >> 8) | ((x & 0x00ff00ff00ff00ff) << 8);
        x = ((x & 0xffff0000ffff0000) >> 16) | ((x & 0x0000ffff0000ffff) << 16);
        return (x >> 32) | (x << 32);
    }

    function _run(uint160 addr, bytes memory input, uint256 expected) private view returns (bytes memory) {
        (bool ok, bytes memory out) = address(addr).staticcall(input);
        require(ok && out.length == expected);
        return out;
    }

    // RFC 9380 expand_message_xmd for two Fp2 elements (4 x 64 bytes).
    function _hash(bytes32 id, uint64 slot) private view returns (bytes memory) {
        // wincode VotePayloadToSign::Notar, tag 1. Fast certificates use
        // the notarization payload, even though they finalize the block.
        bytes32 b0 = sha256(abi.encodePacked(bytes32(0), bytes32(0),
            hex"01", _le(slot), id, shredVersionLE, hex"010000", DST_PRIME));
        bytes32 t;
        bytes memory lo;
        bytes memory pair;
        bytes memory point;
        for (uint8 i = 1; i <= 8; ++i) {
            bytes32 next = sha256(abi.encodePacked(b0 ^ t, i, DST_PRIME));
            if (i % 2 == 0) {
                // MODEXP with exponent 1 gives OS2IP(b[i-1] || b[i]) mod p.
                bytes memory reduced = _run(5, abi.encodePacked(
                    uint256(64), uint256(1), uint256(48), t, next, hex"01", PRIME), 48);
                if (i % 4 == 2) {
                    lo = reduced;
                } else {
                    pair = _run(0x11, abi.encodePacked(bytes16(0), lo, bytes16(0), reduced), 256);
                    point = i == 4 ? pair : _run(0x0d, bytes.concat(point, pair), 256);
                }
            }
            t = next;
        }
        return point;
    }

    /// EIP-2537 validates both subgroup memberships during the pairing check.
    /// Reject any bitmap other than the one enrolled rank, and identity signatures.
    function verify(bytes32 blockId, uint64 slot, bytes calldata proof) external view returns (bool) {
        if (slot == 0 || slot >= 128 || proof.length != 260 || bytes4(proof) != 0x00010001)
            return false;
        if (keccak256(proof[4:]) == keccak256(new bytes(256))) return false;
        bytes memory pairs = abi.encodePacked(x0,x1,y0,y1,_hash(blockId,slot),NEG_G1,proof[4:]);
        (bool ok, bytes memory v) = address(0x0f).staticcall{gas: 150000}(pairs);
        return ok && v.length == 32 && bytes32(v) == bytes32(uint256(1));
    }
}
