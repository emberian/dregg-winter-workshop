// SPDX-License-Identifier: MIT OR Apache-2.0
// Written by `eth-h2h evm-vectors` (bench/eth-h2h). Do not edit.
pragma solidity ^0.8.30;

library Vectors {
    uint256 internal constant EXT_CASES = 8;

    /// `a`, `b` and `a * b` in GF(2^320), five limbs each.
    function ext(uint256 i) internal pure returns (uint64[15] memory) {
        if (i == 0) return [uint64(0xffffffffffffffff), 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0x0000000000000000, 0x5555555555555513, 0x0000000000000000, 0x0000000000000000, 0x5555555555555513];
        if (i == 1) return [uint64(0x8000000000000000), 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x8000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x0000000000000000, 0x8000000000000000, 0xc00000000000005a, 0x0000000000000000, 0xc00000000000005a, 0xc00000000000005a, 0xc00000000000005a];
        if (i == 2) return [uint64(0x3f2800d6569e01b4), 0x606f949a3cebd0b7, 0xc69bba40dddccad6, 0xbdc162a6bf8906c3, 0xacccfee2b873c40e, 0x2208ba58d97fe006, 0x7942b05e77b9de46, 0xf7bfd187e61dfc7a, 0x6ba9915de3259902, 0x0bf76c2887c5d2b0, 0x0886d48986d62f6b, 0x61ac0ded9e20594f, 0x5d7e240f6746717f, 0x9d43a8d953b8838f, 0x14353e29eaf22047];
        if (i == 3) return [uint64(0xd7eda3f877c2f515), 0x73e1da3f024c95bf, 0xa4338db77b728354, 0x04175a80ffea3352, 0x79774e11a59b73b4, 0xb13b0ca3dedc2853, 0x82237f5562e7e4c3, 0x6d4d5a297ad77bca, 0x0cb68093bdff67bd, 0xa099ad97a5ced632, 0xd95a279eec1a382b, 0x92a4b36a458b4209, 0x600517b51a91fd0d, 0xf6bbfe6c67679707, 0x717f77904fd008b8];
        if (i == 4) return [uint64(0x8b3948712dca871e), 0xa554d8b5c6f31590, 0xf76802b85c7f97bb, 0x189af48e0d7de654, 0x0010c6e3e3e40898, 0x5f299b8f9120e689, 0xde716cac90e22504, 0x9c985c99f576204e, 0x7fc3cac960011f8e, 0xa09e71eaad153e31, 0x1b623a44a06cdb93, 0x9c601ae7a63b229d, 0xee8b5d43597a5dea, 0xbe3994384c382203, 0x75c6c8ee0befe679];
        if (i == 5) return [uint64(0xaa7f578deadcb80d), 0xae08554e955ca23d, 0x2c3d52d8a36b3439, 0x931bd6f73645cc11, 0x9ca95bef374a63c9, 0x9e43fbf63d59254e, 0x6cb401a3aacb0484, 0x057f0b8d58d5338d, 0x9e6b1f65640ddaaa, 0x857a914f41d82b9f, 0x6ce2f0381c71eb6b, 0x8d183e541b7781b8, 0x9e456c10df45b067, 0xf8a1428f81b3c5d3, 0x145054e3dcbae22a];
        if (i == 6) return [uint64(0x69f087c394329c08), 0xb0a47cd6ba5cfb30, 0x92d4e82b02fc8ec6, 0x5906df6076b4065b, 0x8bc43332aabd9897, 0x48ea85919f502666, 0x1646de40d3ffdfaa, 0x7f7b750243708a95, 0x07d59e1a57066ec0, 0x47d82684cbd1d21d, 0xe9ba794c5d81a179, 0xc11005e5b7b28b9d, 0x8509b7587839fb2e, 0xe5b75f1996a348dc, 0x3eb33076a9f9b29b];
        if (i == 7) return [uint64(0x1e8cb663a18356f9), 0x0efe9a42f0e2ce14, 0x8fa1813209620e88, 0x21c427daa5086895, 0xbf4fb308a542fd04, 0xbc638cc0c8ebb9fe, 0x098c6ba1a6b1d10d, 0xda63489bd07751ef, 0x17f6f28c5926248c, 0xa683ae425b06cbc5, 0x603d6a5cd65fcb00, 0xdf13101e5eddb8aa, 0x580a6fb664d60928, 0xdcf855a635728407, 0x9da23cf47bb37cf0];
        revert();
    }

    uint256 internal constant BASE_CASES = 8;

    /// `a`, `b` and `a * b` in GF(2^64).
    function base(uint256 i) internal pure returns (uint64[3] memory) {
        if (i == 0) return [uint64(0xffffffffffffffff), 0xffffffffffffffff, 0x5555555555555513];
        if (i == 1) return [uint64(0x8000000000000000), 0x8000000000000000, 0xc00000000000005a];
        if (i == 2) return [uint64(0x0000000000000001), 0x000000000000001b, 0x000000000000001b];
        if (i == 3) return [uint64(0x373cfc1de95e9712), 0xd68690230ab3aebc, 0x30a474ad9b9e8a1c];
        if (i == 4) return [uint64(0xeda4dfa25858e6e1), 0x1dbc199b88d5cf6c, 0x38e47a38a01dfbbf];
        if (i == 5) return [uint64(0x731210e44cbe3ff2), 0x39ee5cec924cff0d, 0xc0c49ddac6d74607];
        if (i == 6) return [uint64(0xa1e7a6544cd005b3), 0xbea4d46c820ea978, 0xfc55a852f26656d5];
        if (i == 7) return [uint64(0x092b0dbad9dbea2a), 0xb4142183892b977e, 0xbd4cf3111f78af14];
        revert();
    }

    /// A state and its image under Keccak-p[1600, 12].
    function permutation() internal pure returns (uint64[25] memory input, uint64[25] memory output) {
        input = [uint64(0x004b74600993dfd0), 0x996b56a2ce530c6f, 0x10b48c74ddef51b7, 0x47f5288aa01e02d4, 0x8bc1517865260bd1, 0xa263bb4e3a189386, 0x054a0c84347a8321, 0x3a6ddab24e189e67, 0x48969a881259d69b, 0xb5154a45e937a3f6, 0x857efa6a3911f131, 0xeee2f441ea1fbe93, 0x882a2f7c93aa452e, 0xa0b9a700fcf19a24, 0x82aeefbb120a7010, 0x22246f81695060f0, 0x7ad78d27cbe6fc31, 0xaf02d623995a1d89, 0xa4a8beff1cbaebf2, 0xd5b4915cd40d22a5, 0x2c85a0b8a9f931a0, 0xb87a9149d754abc3, 0xf26f05a520009254, 0x3f32e6bb74ce8670, 0xe54781a3efb0877c];
        output = [uint64(0x957b02326d93b14a), 0x5533a620ae6f5c5a, 0xd6d377bc32a82872, 0x04225eee1bcd2f42, 0xb555356fb5e0fd98, 0xe61d2a40764c85ca, 0x8d238c7c18060d1f, 0x5d1bb22c949ae81a, 0x28d21c79f13c5f29, 0x3323f97276fae059, 0x4c067736b46ca493, 0xca08b051a6101215, 0x388c6907c09b7e57, 0x65d269d1e66c212e, 0x95fee6ef21a1a32c, 0x8c4b840d2df24b7d, 0xb2f7d0115573dd0d, 0x4d0084a29864aafc, 0x7fe6bb605bdf07f2, 0xae22c5cb5245f77e, 0xb4289a31fe16b304, 0x46439b4463132bbc, 0x2bd3b6278fb815d1, 0xfe544aa2cb624bb1, 0xc68879ca0e13ce03];
    }

    /// Two 50-byte children and their Merkle node.
    function node() internal pure returns (bytes memory left, bytes memory right, bytes memory digest) {
        left = hex"7280dda41bbf1c12aaef245824bced58c005adc06d2f3fa186cb7a26ac71d746ca6f096f4313bd5480b13a6ada0bed20ac15";
        right = hex"b5929b663670ac812c5c1422621af8190dabde6f1b3d5df96c2c78be4583ea87447aa08348a68920b863addc87fcb59c290b";
        digest = hex"1c1a89fc9af7ee5b7572fc8bb47cdeee6910ed90cfbdb5f13d071dbb62228eaa8ff579fe10c15c28cee5fdfd22e0dbec9c89";
    }
}
