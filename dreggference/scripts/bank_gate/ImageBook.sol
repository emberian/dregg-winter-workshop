// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.30;

interface IImageXof {
    function digest(bytes calldata) external pure returns (bytes memory);
    function chunk(bytes calldata, uint64) external pure returns (bytes32);
    function chunks4(bytes calldata, uint64) external pure returns (bytes32[4] memory);
    function compress(bytes32, bytes calldata, uint64, uint32, uint32) external pure returns (bytes32);
    function expand(bytes32, bytes calldata, uint32, uint32) external pure returns (bytes memory);
}

/// Anyone can provide content. Only computed account vectors are recorded.
contract ImageBook {
    IImageXof public immutable xof;
    mapping(bytes32 => mapping(bytes32 => bytes32)) public body;

    function known(bytes32 key, bytes32 digest) external view returns (bool) {
        return body[key][digest] != 0;
    }

    // Policy identity excludes the independently measured lamport balance,
    // including the owner, executable flag, key and every data byte.
    function commitment(bytes calldata head, bytes calldata middle, bytes calldata tail)
        private pure returns (bytes32)
    {
        return sha256(abi.encodePacked("DRGIMG01", sha256(head[8:]), sha256(middle), sha256(tail)));
    }
    mapping(bytes32 => bytes32) internal subtrees;
    // A later lamport credit changes only the first eight bytes.
    // Cache the verified sibling chain from chunk zero through the root.
    mapping(bytes32 => bytes32[]) private paths;
    bytes32 constant IV = hex"67e6096a85ae67bb72f36e3c3af54fa57f520e518c68059babd9831f19cde05b";
    event Image(bytes32 indexed key, bytes vector);

    constructor(address engine) {
        require(engine.code.length > 0);
        xof = IImageXof(engine);
    }

    function id(uint32 start, uint8 width, bytes32 hash) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked(start, width, hash));
    }

    function cached(uint32 start, uint8 width, bytes32 hash) external view returns (bool) {
        return subtrees[id(start, width, hash)] != 0;
    }

    function parent(bytes32 left, bytes32 right) private view returns (bytes32) {
        return xof.compress(IV, abi.encodePacked(left, right), 0, 64, 4);
    }

    /// Exact aligned runs of 1, 2, 4 or 8 full interior chunks.
    function cache(uint32 start, bytes calldata data) external {
        require(data.length > 0 && data.length <= 8192 && data.length % 1024 == 0);
        uint8 width = uint8(data.length / 1024);
        require((width & (width - 1)) == 0 && start % width == 0);
        bytes32 index = id(start, width, sha256(data));
        if (subtrees[index] != 0) return;
        bytes32[8] memory layer;
        if (width >= 4) {
            for (uint256 i; i < width; i += 4) {
                bytes32[4] memory batch = xof.chunks4(data[1024*i:1024*(i+4)], uint64(start) + uint64(i));
                for (uint256 j; j < 4; ++j) layer[i+j] = batch[j];
            }
        } else {
            for (uint256 i; i < width; ++i)
                layer[i] = xof.chunk(data[1024*i:1024*(i+1)], uint64(start) + uint64(i));
        }
        for (uint256 m = width; m > 1; m >>= 1)
            for (uint256 i; i < m; i += 2)
                layer[i/2] = parent(layer[i], layer[i+1]);
        require(layer[0] != 0);
        subtrees[index] = layer[0];
    }

    /// 65-byte trailer = executable flag, owner, account address.
    function admit(bytes memory trailer, bytes memory vector, bytes32 content) private {
        require(trailer.length == 65 && uint8(trailer[0]) <= 1 && vector.length == 2048);
        bytes32 key;
        assembly ("memory-safe") { key := mload(add(trailer, 65)) }
        require(content != 0);
        body[key][keccak256(vector)] = content;
        emit Image(key, vector);
    }

    function prepare(bytes calldata image) external {
        require(image.length >= 73 && image.length <= 1024 && bytes8(image[:8]) != 0);
        admit(image[image.length-65:], xof.digest(image), commitment(image,image[:0],image[:0]));
    }

    /// At each set bit of the chunk count the stack contains a complete
    /// subtree. Merge only at an aligned offset, just like binary carry.
    function push(bytes32[16] memory stack, bytes32[16] memory path, uint32 start, uint8 width, bytes32 value)
        private view returns (uint32)
    {
        uint256 level;
        uint256 bit = 1;
        while (bit < width) { ++level; bit <<= 1; }
        require(bit == width && start % width == 0);
        while (start & bit != 0) {
            if (start >> level == 1) path[level] = value;
            value = parent(stack[level], value);
            ++level;
            bit <<= 1;
        }
        stack[level] = value;
        return start + width;
    }

    /// Middle runs: width byte followed by SHA256(subtree bytes).
    /// Head contains the nonzero lamport balance, tail the whole trailer.
    function finish(bytes calldata head, bytes calldata middle, bytes calldata tail) external {
        require(head.length == 1024 && bytes8(head[:8]) != 0);
        require(middle.length % 33 == 0 && tail.length > 0 && tail.length <= 1088);
        bytes memory trailer;
        if (tail.length >= 65) {
            trailer = tail[tail.length-65:];
        } else {
            require(middle.length == 0);
            trailer = bytes.concat(head[959+tail.length:],tail);
        }
        bytes32 content = commitment(head, middle, tail);
        bytes32[] storage saved = paths[content];
        bytes32[16] memory stack;
        bytes32[16] memory path;
        stack[0] = xof.chunk(head, 0);
        if (saved.length != 0) {
            bytes32 left = stack[0];
            uint256 last = saved.length - 1;
            for (uint256 i; i < last; ++i)
                left = parent(left, saved[i]);
            admit(trailer, xof.expand(IV, abi.encodePacked(left, saved[last]), 64, 4), content);
            return;
        }
        // Require the canonical maximal aligned partition. Different
        // decompositions of one image must never change the body pin.
        uint256 remaining;
        for (uint256 i; i < middle.length; i += 33) remaining += uint8(middle[i]);
        uint32 at = 1;
        for (uint256 off; off < middle.length; off += 33) {
            uint8 width = uint8(middle[off]);
            uint8 expected = 8;
            require(width > 0);
            while (expected > remaining || at % expected != 0) expected >>= 1;
            require(width == expected);
            remaining -= width;
            bytes32 cv = subtrees[id(at, width, bytes32(middle[off+1:off+33]))];
            require(cv != 0);
            at = push(stack, path, at, width, cv);
        }
        if (tail.length > 1024)
            at = push(stack, path, at, 1, xof.chunk(tail[:1024], at));
        bytes32 right = xof.chunk(tail[tail.length > 1024 ? 1024 : 0:], at);
        // The last parent alone receives ROOT and all 32 XOF counters.
        for (uint256 level; level < 16; ++level) {
            if (at & 1 != 0) {
                if (at == 1) {
                    if (middle.length >= 33*16) {
                        for (uint256 j; j < level; ++j) saved.push(path[j]);
                        saved.push(right);
                    }
                    admit(trailer, xof.expand(IV, abi.encodePacked(stack[level], right), 64, 4), content);
                    return;
                }
                right = parent(stack[level], right);
            }
            at >>= 1;
        }
        revert();
    }
}
