// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @notice The commitment phases of the Lean-emitted `SolanaKeccakSlab` verifier
///         (`KeccakSlabPcs.bin`, `pcsVerify(uint256[64],bytes)`) on real format-3 proofs
///         (`test/fixtures`): ring switch (both masks' evaluations in its target), BaseFold sum-check, `W_final`, proof of work, query draw, the stage-0 and
///         inner Merkle openings and the final-polynomial check. The hand-off state is seeded both
///         from the Rust crank state after `STEP_INNER_FINAL` (`*.kat.json`, tower basis carried to
///         the polynomial basis) and, for the tiers the constraint-phase contract serves, from its
///         `frontState`. Every proof tamper the Rust rejects in these phases must revert with the
///         Rust error code.
interface PVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseJsonUintArray(string calldata json, string calldata key) external pure returns (uint256[] memory);
    function keyExistsJson(string calldata json, string calldata key) external view returns (bool);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
}

interface IPcs {
    function pcsVerify(uint256[64] calldata state, bytes calldata proof) external view returns (bool);
    function pcsDebug(uint256[64] calldata state, bytes calldata proof, uint256 stop)
        external
        view
        returns (uint256[21] memory);
}

interface IPcsKernels {
    function sqr(uint256 a) external view returns (uint256);
    function scal(uint256 a, uint256 s) external view returns (uint256);
    function toWire(uint256 a) external view returns (uint256);
}

interface IConv3 {
    function toPoly3(uint256 w) external view returns (uint256);
}

interface IFrontState {
    function frontState(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata envelope)
        external
        view
        returns (uint256[64] memory);
}

contract KeccakSlabPcsTest {
    PVm internal constant vm = PVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 val);

    error Mismatch(string what, uint256 got, uint256 want);
    error WrongRevert(string what, bytes got, uint256 want);

    string internal constant FX = "test/fixtures/";

    IPcs internal pcs;
    IPcsKernels internal kern;
    IConv3 internal conv;
    IFrontState internal j128;
    IFrontState internal u80;
    IFrontState internal j106;

    function setUp() public {
        pcs = IPcs(etchAt("keccak.slab.pcs", "artifacts/KeccakSlabPcs.bin"));
        kern = IPcsKernels(etchAt("keccak.slab.pcs.kernels", "artifacts/KeccakSlabPcsKernelTest.bin"));
        conv = IConv3(etchAt("keccak.slab.pcs.conv", "artifacts/KeccakSlabKernelTest.bin"));
        j128 = IFrontState(etchAt("keccak.slab.pcs.front.j128", "artifacts/KeccakSlabVerifierJ128.bin"));
        u80 = IFrontState(etchAt("keccak.slab.pcs.front.u80", "artifacts/KeccakSlabVerifierU80.bin"));
        j106 = IFrontState(etchAt("keccak.slab.pcs.front.j106", "artifacts/KeccakSlabVerifierJ106.bin"));
    }

    function etchAt(string memory salt, string memory path) internal returns (address a) {
        a = address(uint160(uint256(keccak256(bytes(salt)))));
        vm.etch(a, vm.readFileBinary(path));
    }

    /* ---------------------------------------------------------------- fixtures */

    function hexFile(string memory path) internal view returns (bytes memory) {
        bytes memory raw = bytes(vm.readFile(path));
        uint256 n = raw.length;
        while (n > 0 && (raw[n - 1] == 0x0a || raw[n - 1] == 0x0d || raw[n - 1] == 0x20)) n--;
        bytes memory t = new bytes(n + 2);
        t[0] = "0";
        t[1] = "x";
        for (uint256 i = 0; i < n; i++) t[i + 2] = raw[i];
        return vm.parseBytes(string(t));
    }

    function hexField(string memory json, string memory key) internal view returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.parseJsonString(json, key)));
    }

    /// Element `k` (24 bytes) of a concatenated tower `Ext3` field, in the polynomial basis.
    function ext(bytes memory b, uint256 k) internal view returns (uint256) {
        uint256 w;
        for (uint256 i = 0; i < 24; i++) w |= uint256(uint8(b[24 * k + i])) << (248 - 8 * i);
        return conv.toPoly3(w);
    }

    function checkpoint(string memory kat, string memory name) internal view returns (string memory key) {
        for (uint256 i = 0; i < 40; i++) {
            key = string.concat(".checkpoints[", vm.toString(i), "]");
            if (keccak256(bytes(vm.parseJsonString(kat, string.concat(key, ".after")))) == keccak256(bytes(name))) {
                return key;
            }
        }
        revert("no checkpoint");
    }

    function word32(bytes memory b, uint256 off) internal pure returns (uint256 w) {
        for (uint256 i = 0; i < 32; i++) w |= uint256(uint8(b[off + i])) << (248 - 8 * i);
    }

    struct Fx {
        string base;
        string meta;
        string kat;
        bytes proof;
    }

    function load(string memory circuit, string memory tier) internal view returns (Fx memory f) {
        f.base = string.concat(FX, circuit, "_", tier);
        f.meta = vm.readFile(string.concat(f.base, ".json"));
        f.kat = vm.readFile(string.concat(f.base, ".kat.json"));
        f.proof = hexFile(string.concat(f.base, ".proof.hex"));
    }

    /// The hand-off state from the Rust crank state after `STEP_INNER_FINAL`.
    function katState(Fx memory f) internal view returns (uint256[64] memory st) {
        string memory k = checkpoint(f.kat, "STEP_INNER_FINAL");
        st[0] = ext(hexField(f.kat, string.concat(k, ".seg_val")), 0);
        st[1] = ext(hexField(f.kat, string.concat(k, ".rho_b")), 0);
        st[2] = ext(hexField(f.kat, string.concat(k, ".zk_g_eval")), 0);
        st[3] = ext(hexField(f.kat, string.concat(k, ".zk_lambda")), 0);
        st[4] = ext(hexField(f.kat, string.concat(k, ".inner_claim")), 0);
        st[5] = ext(hexField(f.kat, string.concat(k, ".gamma_word")), 0);
        uint256 wv = vm.parseJsonUint(f.meta, ".params.word_vars");
        st[6] = wv;
        uint256 rv = uint256(uint8(f.proof[7]));
        st[7] = rv;
        st[8] = vm.parseJsonUint(f.meta, ".params.code_word_vars");
        st[9] = vm.parseJsonUint(f.meta, ".params.pad_vars");
        st[10] = vm.parseJsonUint(f.meta, ".params.log_inv_rate");
        st[11] = vm.parseJsonUint(f.meta, ".params.final_vars");
        st[12] = vm.parseJsonUint(f.meta, ".params.num_trees");
        st[13] = vm.parseJsonUint(f.meta, ".params.queries");
        st[14] = vm.parseJsonUint(f.meta, ".params.pow_bits");
        st[15] = vm.parseJsonUint(f.meta, ".params.security_tier");
        st[16] = word32(f.proof, 12);
        st[17] = ext(hexField(f.kat, string.concat(k, ".zk_g_out")), 0);
        bytes memory rhoJ = hexField(f.kat, string.concat(k, ".rho_j"));
        for (uint256 i = 0; i < 6; i++) st[20 + i] = ext(rhoJ, i);
        bytes memory rhoW = hexField(f.kat, string.concat(k, ".rho_w"));
        for (uint256 i = 0; i < wv; i++) st[26 + i] = ext(rhoW, i);
        // the outer point: r_j (6), r_i (row_vars), r_rb
        bytes memory rJ = hexField(f.kat, string.concat(k, ".r_j"));
        for (uint256 i = 0; i < 6; i++) st[40 + i] = ext(rJ, i);
        bytes memory rI = hexField(f.kat, string.concat(k, ".r_i"));
        for (uint256 i = 0; i < rv; i++) st[46 + i] = ext(rI, i);
        st[46 + rv] = ext(hexField(f.kat, string.concat(k, ".r_rb")), 0);
        bytes memory tr = hexField(f.kat, string.concat(k, ".transcript"));
        st[61] = word32(tr, 0);
        st[62] = uint256(uint8(tr[32])) | (uint256(uint8(tr[33])) << 8) | (uint256(uint8(tr[34])) << 16)
            | (uint256(uint8(tr[35])) << 24);
        st[63] = vm.parseJsonUint(f.kat, string.concat(k, ".proof_cursor"));
    }

    function vkOf(string memory circuit) internal view returns (bytes memory) {
        if (keccak256(bytes(circuit)) == keccak256("smoke_and_row")) return hexFile(string.concat(FX, "smoke_and_row.vk.hex"));
        return vm.readFileBinary(string.concat(FX, circuit, ".vk.bin"));
    }

    function frontSeed(IFrontState front, string memory circuit, Fx memory f) internal view returns (uint256[64] memory) {
        bytes32 vkd = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(f.meta, ".vk_digest"))));
        bytes32 str = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(f.meta, ".statements_root"))));
        return front.frontState(vkd, str, abi.encodePacked(uint32(vkOf(circuit).length), vkOf(circuit), f.proof));
    }

    /* ---------------------------------------------------------------- runs */

    function verify(string memory label, uint256[64] memory st, bytes memory proof) internal {
        uint256 g0 = gasleft();
        bool ok = pcs.pcsVerify(st, proof);
        uint256 used = g0 - gasleft();
        if (!ok) revert Mismatch(label, 0, 1);
        emit log_named_uint(string.concat(label, " pcsVerify gas"), used);
    }

    function expectReject(string memory what, uint256[64] memory st, bytes memory proof, uint256 code) internal view {
        (bool ok, bytes memory ret) =
            address(pcs).staticcall(abi.encodeWithSelector(IPcs.pcsVerify.selector, st, proof));
        if (ok || keccak256(ret) != keccak256(abi.encodeWithSignature("SlabReject(uint256)", code))) {
            revert WrongRevert(what, ret, code);
        }
    }

    function runKat(string memory circuit, string memory tier) internal {
        Fx memory f = load(circuit, tier);
        verify(string.concat(circuit, " ", tier, " (kat seed)"), katState(f), f.proof);
    }

    function runFront(IFrontState front, string memory circuit, string memory tier) internal {
        Fx memory f = load(circuit, tier);
        uint256[64] memory fs = frontSeed(front, circuit, f);
        uint256[64] memory ks = katState(f);
        // the two seeds agree on every word
        for (uint256 i = 0; i < 64; i++) {
            if (fs[i] != ks[i]) revert Mismatch(string.concat("front vs kat word ", vm.toString(i)), fs[i], ks[i]);
        }
        verify(string.concat(circuit, " ", tier, " (front seed)"), fs, f.proof);
    }

    function test_smoke_everyday80() public {
        runKat("smoke_and_row", "everyday80");
    }

    function test_smoke_evmunique80() public {
        runFront(u80, "smoke_and_row", "evmunique80");
    }

    function test_smoke_evmjohnson128() public {
        runFront(j128, "smoke_and_row", "evmjohnson128");
    }

    function test_smoke_evmjohnson106() public {
        runFront(j106, "smoke_and_row", "evmjohnson106");
    }

    function test_joinsplit_d2_evmjohnson128() public {
        runFront(j128, "pool5_joinsplit_d2", "evmjohnson128");
    }

    function test_joinsplit_d2_evmjohnson106() public {
        runFront(j106, "pool5_joinsplit_d2", "evmjohnson106");
    }

    function test_joinsplit_d2_evmunique80() public {
        runKat("pool5_joinsplit_d2", "evmunique80");
    }

    function test_joinsplit_d2_everyday80() public {
        runKat("pool5_joinsplit_d2", "everyday80");
    }

    function test_joinsplit_d12_evmjohnson128() public {
        runFront(j128, "pool5_joinsplit_d12", "evmjohnson128");
    }

    function test_joinsplit_d16_evmjohnson128() public {
        runKat("pool5_joinsplit_d16", "evmjohnson128");
    }

    /// The phase registers after the ring switch and the sum-check are the Rust crank state's.
    function test_checkpoints_smoke_evmjohnson128() public view {
        Fx memory f = load("smoke_and_row", "evmjohnson128");
        uint256[64] memory st = katState(f);
        uint256[21] memory d = pcs.pcsDebug(st, f.proof, 1);
        string memory k = checkpoint(f.kat, "STEP_RING_SWITCH");
        checkTranscript(f.kat, k, d);
        eq("alpha_rs", d[3], ext(hexField(f.kat, string.concat(k, ".alpha_rs")), 0));
        eq("zk_mu", d[4], ext(hexField(f.kat, string.concat(k, ".zk_mu")), 0));
        eq("target_rs", d[5], ext(hexField(f.kat, string.concat(k, ".w_data_acc")), 0));
        d = pcs.pcsDebug(st, f.proof, 2);
        k = checkpoint(f.kat, "STEP_BF_SUMCHECK");
        checkTranscript(f.kat, k, d);
        eq("gamma_bf", d[6], ext(hexField(f.kat, string.concat(k, ".gamma_bf")), 0));
        eq("bf_claim", d[7], ext(hexField(f.kat, string.concat(k, ".bf_claim")), 0));
        eq("r_fold[0]", d[9], ext(hexField(f.kat, string.concat(k, ".r_fold")), 0));
        eq("final_coeffs[0]", d[10], ext(hexField(f.kat, string.concat(k, ".final_coeffs")), 0));
        eq("roots[1]", d[13], word32(hexField(f.kat, string.concat(k, ".roots")), 32));
        // the affine folds' challenges and the final polynomial's high coefficient
        eq("b_fold[0]", d[18], ext(hexField(f.kat, string.concat(k, ".b_fold")), 0));
        eq("d_mask", d[19], ext(hexField(f.kat, string.concat(k, ".d_mask")), 0));
        uint256 nFinal = 1 << vm.parseJsonUint(f.meta, ".params.final_vars");
        eq("high", d[20], ext(hexField(f.kat, string.concat(k, ".final_coeffs")), nFinal));
        d = pcs.pcsDebug(st, f.proof, 4);
        k = checkpoint(f.kat, "STEP_BF_WFINAL");
        checkTranscript(f.kat, k, d);
        bytes memory act = hexField(f.kat, string.concat(k, ".active_idx_u32"));
        uint256 q0 = uint256(uint8(act[0])) | (uint256(uint8(act[1])) << 8) | (uint256(uint8(act[2])) << 16);
        eq("active_idx[0]", d[12], q0);
    }

    function checkTranscript(string memory kat, string memory k, uint256[21] memory d) internal view {
        bytes memory tr = hexField(kat, string.concat(k, ".transcript"));
        eq("transcript", d[0], word32(tr, 0));
        eq("counter", d[1], uint256(uint8(tr[32])) | (uint256(uint8(tr[33])) << 8));
        eq("cursor", d[2], vm.parseJsonUint(kat, string.concat(k, ".proof_cursor")));
    }

    function eq(string memory what, uint256 got, uint256 want) internal pure {
        if (got != want) revert Mismatch(what, got, want);
    }

    /* ---------------------------------------------------------------- negatives */

    function startsWith(string memory s, string memory p) internal pure returns (bool) {
        bytes memory a = bytes(s);
        bytes memory b = bytes(p);
        if (a.length < b.length) return false;
        for (uint256 i = 0; i < b.length; i++) if (a[i] != b[i]) return false;
        return true;
    }

    /// One bit flip in each proof range of the commitment phases: the Rust's error code.
    function tampers(string memory circuit, string memory tier) internal view returns (uint256 n) {
        Fx memory f = load(circuit, tier);
        uint256[64] memory st = katState(f);
        string[6] memory phases = [
            "bitflip_STEP_RING_SWITCH",
            "bitflip_STEP_BF_SUMCHECK",
            "bitflip_STEP_BF_WFINAL",
            "bitflip_STEP_TREE0_LEAVES",
            "bitflip_STEP_TREE0_MERKLE",
            "bitflip_STEP_INNER_TREES"
        ];
        for (uint256 i = 0; vm.keyExistsJson(f.meta, string.concat(".rejections[", vm.toString(i), "]")); i++) {
            string memory key = string.concat(".rejections[", vm.toString(i), "]");
            string memory name = vm.parseJsonString(f.meta, string.concat(key, ".tamper"));
            for (uint256 p = 0; p < 6; p++) {
                if (!startsWith(name, phases[p])) continue;
                uint256 off = vm.parseJsonUint(f.meta, string.concat(key, ".offset"));
                uint256 code = vm.parseJsonUint(f.meta, string.concat(key, ".err"));
                bytes memory bad = bytes.concat(f.proof);
                bad[off] = bad[off] ^ 0x01;
                expectReject(name, st, bad, code);
                n++;
            }
        }
    }

    function test_tampers_smoke_evmjohnson128() public view {
        if (tampers("smoke_and_row", "evmjohnson128") != 6) revert("expected six commitment-phase tampers");
    }

    function test_tampers_smoke_everyday80() public view {
        if (tampers("smoke_and_row", "everyday80") != 6) revert("expected six commitment-phase tampers");
    }

    /// The depth-2 JoinSplit proofs under Everyday80 (rate 1/16, 109 queries) and EvmJohnson106 have
    /// no TREE0_MERKLE byte range (the fixture's rejections list one tamper per non-empty range), so
    /// five phases carry a tamper.
    function test_tampers_joinsplit_d2_everyday80() public view {
        if (tampers("pool5_joinsplit_d2", "everyday80") != 5) revert("expected five commitment-phase tampers");
    }

    function test_tampers_joinsplit_d2_evmjohnson106() public view {
        if (tampers("pool5_joinsplit_d2", "evmjohnson106") != 5) revert("expected five commitment-phase tampers");
    }

    function test_state_and_proof_negatives_smoke_evmjohnson128() public view {
        Fx memory f = load("smoke_and_row", "evmjohnson128");
        uint256[64] memory st = katState(f);
        uint256 cur = st[63];
        // every element of the ring-switch vector s: the first and the last byte of the range
        bytes memory bad = bytes.concat(f.proof);
        bad[cur] = bad[cur] ^ 0x80;
        expectReject("s[0]", st, bad, 10);
        bad = bytes.concat(f.proof);
        bad[cur + 1535] = bad[cur + 1535] ^ 0x01;
        expectReject("s[63]", st, bad, 10);
        // the last Merkle sibling of the last inner tree
        bad = bytes.concat(f.proof);
        bad[bad.length - 1] = bad[bad.length - 1] ^ 0x01;
        expectReject("last sibling", st, bad, 13);
        // a proof cut short and one with a trailing byte
        bytes memory shortP = new bytes(f.proof.length - 1);
        for (uint256 i = 0; i < shortP.length; i++) shortP[i] = f.proof[i];
        expectReject("truncated", st, shortP, 13);
        expectReject("trailing byte", st, bytes.concat(f.proof, hex"00"), 5);
        // the stage-0 root in the hand-off
        uint256[64] memory s2 = st;
        s2[16] ^= 1;
        expectReject("root0", s2, f.proof, 13);
        // the transcript state
        s2 = katState(f);
        s2[61] ^= 1 << 200;
        expectReject("transcript state", s2, f.proof, 11);
        // the ring-switch claim and the inner mask's evaluation
        s2 = katState(f);
        s2[0] ^= 1;
        expectReject("seg_val", s2, f.proof, 10);
        s2 = katState(f);
        s2[2] ^= 1;
        expectReject("zk_g_eval", s2, f.proof, 11);
        // the outer mask: its evaluation, each coordinate of the outer point (r_j, r_i, r_rb) and
        // the number of them. The opening holds the committed coefficients to all of these.
        s2 = katState(f);
        s2[17] ^= 1;
        expectReject("zk_g_out", s2, f.proof, 11);
        for (uint256 i = 0; i < 7 + st[7]; i++) {
            s2 = katState(f);
            s2[40 + i] ^= 1 << 70;
            expectReject("r_outer", s2, f.proof, 11);
        }
        s2 = katState(f);
        s2[7] += 1;
        expectReject("row_vars + 1", s2, f.proof, 11);
        s2 = katState(f);
        s2[7] = 15;
        expectReject("row_vars out of range", s2, f.proof, 5);
        // a rho_w coordinate
        s2 = katState(f);
        s2[26] ^= 1 << 70;
        expectReject("rho_w[0]", s2, f.proof, 11);
        // parameters that disagree with the tier, an unknown tier, a non-canonical field word
        s2 = katState(f);
        s2[14] = 16;
        expectReject("pow bits", s2, f.proof, 5);
        s2 = katState(f);
        s2[15] = 2;
        expectReject("tier", s2, f.proof, 5);
        s2 = katState(f);
        s2[1] |= 1 << 200;
        expectReject("non-canonical rho_b", s2, f.proof, 5);
        // the cursor past the proof
        s2 = katState(f);
        s2[63] = f.proof.length + 1;
        expectReject("cursor", s2, f.proof, 5);
    }

    /* ---------------------------------------------------------------- kernels */

    function test_pcs_field_kernels() public view {
        string memory kat = vm.readFile("artifacts/kats/keccak_slab_pcs_kernels.json");
        uint256[] memory a = vm.parseJsonUintArray(kat, ".a");
        uint256[] memory s = vm.parseJsonUintArray(kat, ".s");
        uint256[] memory sq = vm.parseJsonUintArray(kat, ".sqr");
        uint256[] memory sc = vm.parseJsonUintArray(kat, ".scal");
        uint256[] memory wi = vm.parseJsonUintArray(kat, ".wire");
        for (uint256 i = 0; i < sq.length; i++) {
            eq("sqr", kern.sqr(a[i]), sq[i]);
            eq("wire", kern.toWire(a[i]), wi[i]);
        }
        for (uint256 i = 0; i < sc.length; i++) eq("scal", kern.scal(a[i], s[i]), sc[i]);
    }
}
