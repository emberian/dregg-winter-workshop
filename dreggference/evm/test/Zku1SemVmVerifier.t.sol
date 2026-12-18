// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @notice The Lean-emitted `Zku1SemVmVerifier.bin` (sub-verifiers of the hiding `ZKU1` opening)
///         against known answers from the Rust `dsig_field` / `dsig_binfield`
///         (`artifacts/kats/zku1_sub.json`) and real `BinPcsProof` openings replayed by the Lean
///         `BinPcsVerify` model (`artifacts/kats/zku1_roundchain.json`).
interface Zku1Vm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonUintArray(string calldata json, string calldata key) external pure returns (uint256[] memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function expectRevert() external;
    function lastCallGas() external view returns (uint64 gasLimit, uint64 gasTotalUsed);
}

interface IZku1SemVmVerifier {
    function keccakP12(uint256[25] calldata st) external view returns (uint256[25] memory);
    function duplexRun(uint256[] calldata ops) external view returns (uint256[] memory);
    function chainRun(uint256[] calldata ops) external view returns (uint256[] memory);
    function gf64Mul(uint256 a, uint256 b) external view returns (uint256);
    function extMul(uint256[5] calldata a, uint256[5] calldata b) external view returns (uint256[5] memory);
    function binHashLeaf(uint256 tree, uint256 index, bytes calldata leaf) external view returns (bytes32);
    function binHashNode(uint256 tree, uint256 level, uint256 index, bytes32 left, bytes32 right)
        external
        view
        returns (bytes32);
    function binPathRoot(uint256 tree, uint256 index, bytes calldata leaf, bytes calldata path)
        external
        view
        returns (bytes32);
    function binVerifyPath(uint256 tree, uint256 index, bytes calldata leaf, bytes calldata path, bytes32 root)
        external
        view
        returns (bool);
    function binPcsRoundChain(uint256[25] calldata st, uint256[5] calldata claim, uint256[] calldata plan, bytes calldata wire)
        external
        view
        returns (uint256[5] memory);
}

contract Zku1SemVmVerifierTest {
    Zku1Vm internal constant vm = Zku1Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 val);

    error Mismatch(string what, uint256 i);

    IZku1SemVmVerifier internal z;
    string internal sub;
    string internal rc;

    function setUp() public {
        address a = address(uint160(uint256(keccak256("zku1.sub.lean.etch"))));
        vm.etch(a, vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
        z = IZku1SemVmVerifier(a);
        sub = vm.readFile("artifacts/kats/zku1_sub.json");
        rc = vm.readFile("artifacts/kats/zku1_roundchain.json");
    }

    function _check(bool ok, string memory what, uint256 i) internal pure {
        if (!ok) revert Mismatch(what, i);
    }

    function _fixed25(uint256[] memory v, uint256 off) internal pure returns (uint256[25] memory o) {
        for (uint256 i = 0; i < 25; i++) o[i] = v[off + i];
    }

    function _fixed5(uint256[] memory v, uint256 off) internal pure returns (uint256[5] memory o) {
        for (uint256 i = 0; i < 5; i++) o[i] = v[off + i];
    }

    function _flip(bytes memory b, uint256 i, uint8 m) internal pure returns (bytes memory c) {
        c = bytes.concat(b);
        c[i] = bytes1(uint8(c[i]) ^ m);
    }

    function test_CodeFitsEip170() public view {
        bytes memory code = vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin");
        _check(code.length > 0 && code.length <= 24576, "eip170", code.length);
    }

    function test_KeccakP12MatchesRust() public {
        uint256[] memory i = vm.parseJsonUintArray(sub, ".keccak_in");
        uint256[] memory o = vm.parseJsonUintArray(sub, ".keccak_out");
        uint256 g = gasleft();
        uint256[25] memory got = z.keccakP12(_fixed25(i, 0));
        emit log_named_uint("gas keccakP12 call", g - gasleft());
        for (uint256 k = 0; k < 25; k++) _check(got[k] == o[k], "keccak lane", k);
        uint256[25] memory bad = _fixed25(i, 0);
        bad[24] = 1 << 64;
        vm.expectRevert();
        z.keccakP12(bad);
    }

    function test_DuplexTranscriptMatchesRust() public {
        uint256[] memory ops = vm.parseJsonUintArray(sub, ".transcript_ops");
        uint256[] memory want = vm.parseJsonUintArray(sub, ".transcript_drawn");
        uint256 g = gasleft();
        uint256[] memory got = z.duplexRun(ops);
        emit log_named_uint("gas duplexRun (BinTranscript schedule)", g - gasleft());
        _check(got.length == want.length, "drawn count", got.length);
        for (uint256 k = 0; k < want.length; k++) _check(got[k] == want[k], "drawn word", k);
        // A changed absorbed word moves every draw after it.
        ops[3] ^= 1;
        uint256[] memory moved = z.duplexRun(ops);
        _check(moved[0] != want[0], "mutated absorb", 0);
        // An op word above align reverts.
        ops[3] = (1 << 64) + 2;
        vm.expectRevert();
        z.duplexRun(ops);
    }

    /// The same word schedule on the in-EVM `Keccak-p[1600, 12]` duplex and on the native
    /// Keccak-256 chain (`Dsig.Emit.KeccakChain`): 40 rounds of 16 absorbed words and 5 drawn ones,
    /// the shape of a sum-check transcript (840 ops; the duplex makes about 80 permutations, the
    /// chain about 80 closes of two KECCAK256 each).
    function test_TranscriptEngineGas() public {
        uint256[] memory ops = new uint256[](840);
        uint256 n = 0;
        for (uint256 r = 0; r < 40; r++) {
            for (uint256 i = 0; i < 16; i++) ops[n++] = uint256(keccak256(abi.encode(r, i))) >> 192;
            for (uint256 i = 0; i < 5; i++) ops[n++] = 1 << 64;
        }
        uint256[] memory a = z.duplexRun(ops);
        emit log_named_uint("duplexRun 640 absorbs + 200 draws (keccakP12 in EVM)", _last());
        uint256[] memory b = z.chainRun(ops);
        emit log_named_uint("chainRun 640 absorbs + 200 draws (native KECCAK256)", _last());
        _check(a.length == 200 && b.length == 200, "draws", b.length);
        uint256[] memory few = new uint256[](40);
        for (uint256 i = 0; i < 40; i++) few[i] = ops[i];
        z.chainRun(few);
        emit log_named_uint("chainRun first 40 ops", _last());
        z.duplexRun(few);
        emit log_named_uint("duplexRun first 40 ops", _last());
    }

    function test_FieldProductsMatchRust() public {
        uint256[] memory a = vm.parseJsonUintArray(sub, ".gf64.a");
        uint256[] memory b = vm.parseJsonUintArray(sub, ".gf64.b");
        uint256[] memory c = vm.parseJsonUintArray(sub, ".gf64.c");
        uint256 g = gasleft();
        uint256 c0 = z.gf64Mul(a[0], b[0]);
        emit log_named_uint("gas gf64Mul call", g - gasleft());
        _check(c0 == c[0], "gf64", 0);
        for (uint256 k = 1; k < a.length; k++) _check(z.gf64Mul(a[k], b[k]) == c[k], "gf64", k);
        uint256[] memory ea = vm.parseJsonUintArray(sub, ".ext.a");
        uint256[] memory eb = vm.parseJsonUintArray(sub, ".ext.b");
        uint256[] memory ec = vm.parseJsonUintArray(sub, ".ext.c");
        for (uint256 k = 0; k < ea.length / 5; k++) {
            g = gasleft();
            uint256[5] memory got = z.extMul(_fixed5(ea, 5 * k), _fixed5(eb, 5 * k));
            if (k == 0) emit log_named_uint("gas extMul call", g - gasleft());
            for (uint256 l = 0; l < 5; l++) _check(got[l] == ec[5 * k + l], "ext limb", 5 * k + l);
        }
        vm.expectRevert();
        z.gf64Mul(1 << 64, 1);
    }

    function _flip32(bytes32 b, uint256 i, uint8 m) internal pure returns (bytes32) {
        return b ^ bytes32(uint256(m) << (8 * (31 - i)));
    }

    function _word(bytes memory b, uint256 off) internal pure returns (bytes32 w) {
        assembly ("memory-safe") {
            w := mload(add(add(b, 32), off))
        }
    }

    function _last() internal view returns (uint256 g) {
        (, uint64 used) = vm.lastCallGas();
        g = used;
    }

    /// The Keccak suite at 32 bytes (`BinMerkleHash::keccak(W32)`): one KECCAK256 a node.
    function test_MerkleNodeMatchesRust() public {
        bytes32 l = bytes32(vm.parseJsonBytes(sub, ".node.left"));
        bytes32 r = bytes32(vm.parseJsonBytes(sub, ".node.right"));
        bytes32 digest = bytes32(vm.parseJsonBytes(sub, ".node.digest"));
        _check(z.binHashNode(3, 7, 21, l, r) == digest, "node", 0);
        // The same bytes computed by Solidity's keccak256 over the header and the children.
        bytes32 direct = keccak256(abi.encodePacked(bytes1(0x1B), uint64(3), uint64(7), uint64(21), bytes1(0), l, r));
        _check(direct == digest, "node header", 0);
        _check(z.binHashNode(3, 7, 22, l, r) != digest, "node index", 0);
        _check(z.binHashNode(3, 7, 21, r, l) != digest, "children order", 0);
        vm.expectRevert();
        z.binHashNode(1 << 64, 7, 21, l, r);
    }

    function test_MerklePathsMatchRustAndMovedInputs() public {
        for (uint256 k = 0; k < 4; k++) {
            string memory p = string.concat(".paths[", _dec(k), "]");
            uint256 tree = vm.parseJsonUint(sub, string.concat(p, ".tree"));
            uint256 index = vm.parseJsonUint(sub, string.concat(p, ".index"));
            bytes memory leaf = vm.parseJsonBytes(sub, string.concat(p, ".leaf"));
            bytes memory path = vm.parseJsonBytes(sub, string.concat(p, ".path"));
            bytes32 root = bytes32(vm.parseJsonBytes(sub, string.concat(p, ".root")));
            _check(z.binVerifyPath(tree, index, leaf, path, root), "path", k);
            _check(z.binPathRoot(tree, index, leaf, path) == root, "path root", k);
            _check(!z.binVerifyPath(tree, index, leaf, _flip(path, 17, 1), root), "changed sibling", k);
            _check(!z.binVerifyPath(tree, index, leaf, path, _flip32(root, 0, 0x80)), "changed root", k);
            _check(!z.binVerifyPath(tree, index, _flip(leaf, 3, 4), path, root), "changed leaf", k);
            _check(!z.binVerifyPath(tree, index ^ 1, leaf, path, root), "moved leaf", k);
            _check(!z.binVerifyPath(tree + 1, index, leaf, path, root), "other tree", k);
        }
        bytes memory l0 = vm.parseJsonBytes(sub, ".paths[0].leaf");
        bytes memory p0 = vm.parseJsonBytes(sub, ".paths[0].path");
        bytes32 r0 = bytes32(vm.parseJsonBytes(sub, ".paths[0].root"));
        vm.expectRevert();
        z.binVerifyPath(0, 11 + 32, l0, p0, r0);
    }

    /// Execution gas of the Keccak-suite entry points (`lastCallGas`): a node, a 512-byte leaf, and
    /// the height-17 one-leaf opening carried by the `jsp2.q1` known answer.
    function test_KeccakMerkleGas() public {
        z.binHashNode(3, 7, 21, bytes32(uint256(1)), bytes32(uint256(2)));
        emit log_named_uint("keccak32 binHashNode", _last());
        bytes memory o = vm.parseJsonBytes(sub, ".jsp2.q1");
        bytes32 root = _word(o, 0);
        uint256 index = uint256(_word(o, 64));
        bytes memory leaf = new bytes(512);
        for (uint256 i = 0; i < 512; i++) leaf[i] = o[96 + i];
        bytes memory path = new bytes(o.length - 608);
        for (uint256 i = 0; i < path.length; i++) path[i] = o[608 + i];
        _check(path.length == 17 * 32, "height", path.length);
        z.binHashLeaf(0, index, leaf);
        emit log_named_uint("keccak32 binHashLeaf 512 B", _last());
        _check(z.binVerifyPath(0, index, leaf, path, root), "height-17 path", 0);
        emit log_named_uint("keccak32 binVerifyPath height 17, 512 B leaf", _last());
    }

    function _chain(string memory key) internal view returns (uint256[25] memory st, uint256[5] memory claim, uint256[] memory plan, bytes memory wire, uint256[] memory fin) {
        st = _fixed25(vm.parseJsonUintArray(rc, string.concat(key, ".st")), 0);
        claim = _fixed5(vm.parseJsonUintArray(rc, string.concat(key, ".claim")), 0);
        plan = vm.parseJsonUintArray(rc, string.concat(key, ".plan"));
        wire = vm.parseJsonBytes(rc, string.concat(key, ".wire"));
        fin = vm.parseJsonUintArray(rc, string.concat(key, ".final"));
    }

    function _same(uint256[5] memory a, uint256[] memory b) internal pure returns (bool) {
        for (uint256 i = 0; i < 5; i++) if (a[i] != b[i]) return false;
        return true;
    }

    function test_BinPcsRoundChainOnRealOpenings() public {
        string[2] memory keys = [string(".c13"), ".c17"];
        for (uint256 k = 0; k < 2; k++) {
            (uint256[25] memory st, uint256[5] memory claim, uint256[] memory plan, bytes memory wire, uint256[] memory fin) =
                _chain(keys[k]);
            uint256 g = gasleft();
            uint256[5] memory got = z.binPcsRoundChain(st, claim, plan, wire);
            emit log_named_uint(k == 0 ? "gas binPcsRoundChain c13" : "gas binPcsRoundChain c17", g - gasleft());
            _check(_same(got, fin), "final claim", k);
        }
    }

    function test_BinPcsRoundChainRefusesMutations() public {
        (uint256[25] memory st, uint256[5] memory claim, uint256[] memory plan, bytes memory wire, uint256[] memory fin) =
            _chain(".c17");
        // A flipped bit of the first round's c0, of a fold term, of the inner root, of the claim.
        _check(!_same(z.binPcsRoundChain(st, claim, plan, _flip(wire, 0, 1)), fin), "c0", 0);
        _check(!_same(z.binPcsRoundChain(st, claim, plan, _flip(wire, 100, 2)), fin), "fold term", 0);
        _check(!_same(z.binPcsRoundChain(st, claim, plan, _flip(wire, 645, 1)), fin), "inner root", 0);
        claim[0] ^= 1;
        _check(!_same(z.binPcsRoundChain(st, claim, plan, wire), fin), "claim", 0);
        claim[0] ^= 1;
        // A plan that misreads the wire reverts.
        plan[0] = 2;
        vm.expectRevert();
        z.binPcsRoundChain(st, claim, plan, wire);
    }

    function _dec(uint256 v) internal pure returns (string memory) {
        if (v == 0) return "0";
        bytes memory b;
        while (v > 0) {
            b = bytes.concat(bytes1(uint8(48 + v % 10)), b);
            v /= 10;
        }
        return string(b);
    }
}
