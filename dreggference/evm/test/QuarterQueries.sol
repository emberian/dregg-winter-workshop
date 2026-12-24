// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {QuarterPivots} from "./QuarterPivots.sol";

interface IQuarterP12 {
    function keccakP12(uint256[25] calldata st) external view returns (uint256[25] memory);
}

/// Experimental continuation of BinPcsTerminal, for the Standard128 JSPQ schedule.
/// The caller must authenticate the terminal inputs and check folds and tree hashes.
abstract contract QuarterQueries {
    IQuarterP12 private constant P12 = IQuarterP12(address(0xB171));
    /// Where a Quarter wire's opening begins (Lean `Jsp2Statement.prefixBytes`), its bytes beside fibers and
    /// siblings (`Jsp2Statement.openingBytes`), and, from its beginning, its stage count and its fibers.
    uint256 internal constant OPENING = 21432;
    uint256 internal constant OPENING_FIXED = 16240;
    uint256 internal constant STAGES = 16192;
    uint256 internal constant FIBERS = 16208;

    function leWord(bytes calldata p, uint256 i) private pure returns (uint256 x) {
        x = uint64(bytes8(p[i:i + 8]));
        x = ((x & 0xff00ff00ff00ff) << 8) | ((x >> 8) & 0xff00ff00ff00ff);
        x = ((x & 0xffff0000ffff) << 16) | ((x >> 16) & 0xffff0000ffff);
        x = ((x & 0xffffffff) << 32) | (x >> 32);
    }

    function drawQuarter(uint256[135] memory answers, uint256 nonce)
        internal
        view
        returns (uint256[58] memory sorted, uint256 n)
    {
        // dsig-field/duplex.rs drops unread squeeze words on the first absorb.
        uint256[25] memory s;
        for (uint256 i; i < 25; ++i) {
            s[i] = answers[i];
        }
        s[0] ^= nonce;
        s[1] ^= 0x30;
        s[16] ^= 1 << 63;
        s = P12.keccakP12(s);
        require(s[0] & 0x3ffff == 0, "Quarter grind");
        for (uint256 i = 1; i <= 58; ++i) {
            if (i % 17 == 0) {
                s[0] ^= 0x30;
                s[16] ^= 1 << 63;
                s = P12.keccakP12(s);
            }
            uint256 q = s[i % 17] & 0x1ffff;
            uint256 j = n;
            while (j > 0 && sorted[j - 1] > q) --j;
            if (j != 0 && sorted[j - 1] == q) continue;
            for (uint256 k = n; k > j; --k) {
                sorted[k] = sorted[k - 1];
            }
            sorted[j] = q;
            ++n;
        }
    }

    // Call with the same tree and answers as checkQueries.
    function checkPivots(bytes calldata tree, uint256[135] memory answers) internal view {
        uint256 n = uint256(bytes32(tree[48:80]));
        require(n > 0 && n <= 58, "pivot count");
        for (uint256 i; i < n; ++i) {
            uint256 rec = 80 + i * 544;
            QuarterPivots.check(uint256(bytes32(tree[rec:rec + 32])), answers);
        }
    }

    function checkQueries(bytes calldata proof, bytes calldata tree, uint256[135] memory answers) internal view {
        require(proof.length >= OPENING + OPENING_FIXED && proof.length <= 95960, "Quarter size");
        require(bytes8(proof[:8]) == bytes8("JSPQ") && bytes8(proof[OPENING:OPENING + 8]) == bytes8("ZKU1"), "tags");
        require(leWord(proof, OPENING + 8) == 1 && leWord(proof, OPENING + 64) == 20 && leWord(proof, OPENING + 1712) == 1, "profile");
        require(keccak256(proof[OPENING + 16:OPENING + 64]) == keccak256(tree[:48]), "root");
        // The intervening 11,912 bytes are the terminal's counted message arrays.
        require(leWord(proof, OPENING + STAGES) == 1 && leWord(proof, proof.length - 8) == 0, "stage count");
        (uint256[58] memory q, uint256 n) = drawQuarter(answers, leWord(proof, proof.length - 16));
        require(n == uint256(bytes32(tree[48:80])) && leWord(proof, OPENING + STAGES + 8) == n * 59, "fiber count");
        uint256 end = OPENING + FIBERS + n * 472;
        require(leWord(proof, end) == 0, "extension fibers");
        uint256 siblings = leWord(proof, end + 8);
        require(siblings <= 644 && proof.length == end + 32 + siblings * 48, "sibling count");
        require(keccak256(proof[end + 16:proof.length - 16]) == keccak256(tree[80 + n * 544:]), "siblings");
        for (uint256 i; i < n; ++i) {
            uint256 rec = 80 + i * 544;
            require(q[i] == uint256(bytes32(tree[rec:rec + 32])), "query");
            // First-five pivot path only. The fold checker constrains the missing
            // words. Call checkPivots separately to establish canonical selection.
            uint256 off = OPENING + FIBERS + i * 472;
            require(keccak256(proof[off:off + 472]) == keccak256(tree[rec + 72:rec + 544]), "fiber");
        }
    }
}
