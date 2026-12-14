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
}

interface IZku1SemVmVerifier {
    function keccakP12(uint256[25] calldata st) external view returns (uint256[25] memory);
    function duplexRun(uint256[] calldata ops) external view returns (uint256[] memory);
    function gf64Mul(uint256 a, uint256 b) external view returns (uint256);
    function extMul(uint256[5] calldata a, uint256[5] calldata b) external view returns (uint256[5] memory);
    function binHashLeaf(uint256 tree, uint256 index, bytes calldata leaf) external view returns (bytes memory);
    function binHashNode(uint256 tree, uint256 level, uint256 index, bytes calldata children)
        external
        view
        returns (bytes memory);
    function binPathRoot(uint256 tree, uint256 index, bytes calldata leaf, bytes calldata path)
        external
        view
        returns (bytes memory);
    function binVerifyPath(uint256 tree, uint256 index, bytes calldata leaf, bytes calldata path, bytes calldata root)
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

    function test_MerkleNodeMatchesRust() public {
        bytes memory children = vm.parseJsonBytes(sub, ".node.children");
        bytes memory digest = vm.parseJsonBytes(sub, ".node.digest");
        uint256 g = gasleft();
        bytes memory got = z.binHashNode(3, 7, 21, children);
        emit log_named_uint("gas binHashNode call", g - gasleft());
        _check(keccak256(got) == keccak256(digest), "node", 0);
        _check(keccak256(z.binHashNode(3, 7, 22, children)) != keccak256(digest), "node index bound", 0);
        vm.expectRevert();
        z.binHashNode(3, 0, 21, children);
    }

    function test_MerklePathsMatchRustAndRefuseMutations() public {
        for (uint256 k = 0; k < 4; k++) {
            string memory p = string.concat(".paths[", _dec(k), "]");
            uint256 tree = vm.parseJsonUint(sub, string.concat(p, ".tree"));
            uint256 index = vm.parseJsonUint(sub, string.concat(p, ".index"));
            bytes memory leaf = vm.parseJsonBytes(sub, string.concat(p, ".leaf"));
            bytes memory path = vm.parseJsonBytes(sub, string.concat(p, ".path"));
            bytes memory root = vm.parseJsonBytes(sub, string.concat(p, ".root"));
            uint256 g = gasleft();
            bool ok = z.binVerifyPath(tree, index, leaf, path, root);
            if (k == 0) emit log_named_uint("gas binVerifyPath (height 5)", g - gasleft());
            _check(ok, "honest path", k);
            _check(keccak256(z.binPathRoot(tree, index, leaf, path)) == keccak256(root), "path root", k);
            _check(!z.binVerifyPath(tree, index, leaf, _flip(path, 17, 1), root), "mutated sibling", k);
            _check(!z.binVerifyPath(tree, index, leaf, path, _flip(root, 0, 0x80)), "mutated root", k);
            _check(!z.binVerifyPath(tree, index, _flip(leaf, 3, 4), path, root), "mutated leaf", k);
            _check(!z.binVerifyPath(tree, index ^ 1, leaf, path, root), "moved leaf", k);
            _check(!z.binVerifyPath(tree + 1, index, leaf, path, root), "other stage", k);
        }
        bytes memory l0 = vm.parseJsonBytes(sub, ".paths[0].leaf");
        bytes memory p0 = vm.parseJsonBytes(sub, ".paths[0].path");
        bytes memory r0 = vm.parseJsonBytes(sub, ".paths[0].root");
        vm.expectRevert();
        z.binVerifyPath(0, 11 + 32, l0, p0, r0);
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
