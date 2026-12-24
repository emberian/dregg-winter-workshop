// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @notice What a contract does with a posted batch of WETH9 transfers before any proof: hash the posted words
///         to the public digest of `Weth9BlockCircuit.batchCircuit` (Lean `digestOf`: Keccak-256 of the
///         Keccak-256 digests of 672-byte chunks) and lay out the proof's seventeen public words.
///
///         No contract in this repository verifies the batch's proof: `KeccakSlabVerifier` takes keys whose
///         permutations are rows, `WhirKeccakVerifier` checks an opening and not what was opened, and
///         `Zku1SemVmVerifier` has no receipt entry point. So this measures posting alone, and the state root
///         here moves on nobody's word: it is a cost probe and not a settlement contract.
interface PVm {
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
}

contract PostedBatch {
    bytes32 public stateRoot;

    constructor(bytes32 root) {
        stateRoot = root;
    }

    /// The digest of `posted`, chunk by chunk.
    function digest(bytes calldata posted) public pure returns (bytes32 d) {
        require(posted.length != 0 && posted.length % 672 == 0, "chunks");
        assembly ("memory-safe") {
            let q := div(posted.length, 672)
            let digests := mload(0x40)
            let buf := add(digests, shl(5, q))
            for { let i := 0 } lt(i, q) { i := add(i, 1) } {
                calldatacopy(buf, add(posted.offset, mul(i, 672)), 672)
                mstore(add(digests, shl(5, i)), keccak256(buf, 672))
            }
            d := keccak256(digests, shl(5, q))
        }
    }

    /// The hash of the public words a verifier would be given, and the root written.
    function post(bytes calldata posted, bytes32 rootAfter, address token) external returns (bytes32 statement) {
        uint256 count = _count(posted);
        statement = keccak256(abi.encodePacked(stateRoot, rootAfter, bytes32(uint256(uint160(token))), digest(posted), uint64(count)));
        stateRoot = rootAfter;
    }

    /// The transfer count: the high half of the first posted word, little-endian.
    function _count(bytes calldata posted) internal pure returns (uint256) {
        return uint256(uint8(posted[4])) | uint256(uint8(posted[5])) << 8 | uint256(uint8(posted[6])) << 16 | uint256(uint8(posted[7])) << 24;
    }
}

contract Weth9BatchPosted {
    PVm internal constant vm = PVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_string(string val);

    string internal constant BATCH = "../crates/dreggference-sdk/artifacts/evm/weth9_batch24";

    /// The emitted batch's digest and count are public words 12 to 16 of its proof.
    function test_digest_is_the_proofs() public {
        bytes memory posted = vm.readFileBinary(string.concat(BATCH, ".posted"));
        bytes memory pub = vm.readFileBinary(string.concat(BATCH, ".pub"));
        require(pub.length == 136, "seventeen words");
        bytes32 want;
        assembly { want := mload(add(pub, 128)) }
        PostedBatch p = new PostedBatch(bytes32(uint256(1)));
        require(p.digest(posted) == want, "digest");
        require(posted[4] == pub[128] && posted[5] == pub[129], "count");
        posted[posted.length / 2] ^= 0x01;
        require(p.digest(posted) != want, "another batch");
    }

    /// Posted words shaped as a batch of `n` transfers among `m` holders: address limbs, index words, and
    /// amounts below `2^80`.
    function _shaped(uint256 m, uint256 n) internal pure returns (bytes memory b) {
        uint256 words = 1 + 3 * m + 5 * n;
        b = new bytes((words + 83) / 84 * 672);
        _word(b, 0, m | n << 32);
        for (uint256 i = 0; i < m; i++) {
            uint256 h = uint256(keccak256(abi.encode("holder", i)));
            _word(b, 1 + 3 * i, uint64(h));
            _word(b, 2 + 3 * i, uint64(h >> 64));
            _word(b, 3 + 3 * i, uint32(h >> 128));
        }
        for (uint256 i = 0; i < n; i++) {
            uint256 h = uint256(keccak256(abi.encode("transfer", i)));
            uint256 o = 1 + 3 * m + 5 * i;
            _word(b, o, (h % m) | ((h >> 32) % m) << 32);
            _word(b, o + 1, uint64(h >> 64));
            _word(b, o + 2, uint16(h >> 128));
        }
    }

    function _word(bytes memory b, uint256 k, uint256 v) internal pure {
        for (uint256 j = 0; j < 8; j++) b[8 * k + j] = bytes1(uint8(v >> (8 * j)));
    }

    function _row(uint256 m, uint256 n) internal {
        bytes memory posted = _shaped(m, n);
        PostedBatch p = new PostedBatch(bytes32(uint256(1)));
        bytes memory data = abi.encodeCall(PostedBatch.post, (posted, bytes32(uint256(2)), address(0xC02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2)));
        uint256 g = gasleft();
        (bool ok,) = address(p).call(data);
        g -= gasleft();
        require(ok, "post");
        uint256 z;
        for (uint256 i = 0; i < data.length; i++) if (data[i] == 0) z++;
        uint256 cd = 16 * (data.length - z) + 4 * z;
        emit log_string(
            string.concat(
                "| ", vm.toString(n), " | ", vm.toString(m), " | ", vm.toString(posted.length), " | ", vm.toString(cd), " | ",
                vm.toString(g), " | ", vm.toString(21000 + cd + g), " | ", vm.toString((21000 + cd + g) / n), " |"
            )
        );
    }

    function test_posting_gas() public {
        emit log_string("| transfers | holders | posted B | calldata gas (16/4) | execution gas | total | a transfer |");
        emit log_string("|---|---|---|---|---|---|---|");
        _row(320, 320);
        _row(640, 3840);
        _row(3840, 3840);
    }
}
