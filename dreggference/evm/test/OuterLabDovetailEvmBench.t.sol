// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @notice The Lean-emitted `OuterLabDovetailVerifierN<log_n>` (`artifacts/`,
///         `Dreggference.Evm.OuterLabDovetailVerifier`) on real `dsig-lattice-pcs` Dovetail openings
///         (`test/fixtures/dovetail`, written and verdicted by `dsig-lattice-pcs`'s
///         `evm_dovetail_fixtures` example on the `KeccakChannel` transcript): the honest proof is
///         accepted, every altered one the contract's checks decide is refused with the error that
///         matches the Rust verdict, and the gas is measured.
///
///         Gas columns: `exec` is the gas of the `CALL` to `verifyDovetail` (execution, the cold
///         account access, nothing of the caller's memory); `calldata` the
///         `16 * nonzero + 4 * zero` of the transaction data; `floor` the EIP-7623 floor
///         `40 * nonzero + 10 * zero`; `total` is `21,000 + max(calldata + exec, floor)`.
interface DVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
}

contract OuterLabDovetailEvmBench {
    event log_string(string val);

    DVm internal constant vm = DVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    error Check(string what);

    function _verifier(uint256 logN) internal pure returns (address) {
        return address(uint160(0xd0e7a11000 + logN));
    }

    function setUp() public {
        for (uint256 n = 16; n <= 22; n += 2) {
            vm.etch(
                _verifier(n),
                vm.readFileBinary(string.concat("artifacts/OuterLabDovetailVerifierN", vm.toString(n), ".bin"))
            );
        }
    }

    function _calldataGas(bytes memory data) internal pure returns (uint256 standard, uint256 floor) {
        uint256 z;
        for (uint256 i = 0; i < data.length; i++) {
            if (data[i] == 0) z++;
        }
        standard = 16 * (data.length - z) + 4 * z;
        floor = 40 * (data.length - z) + 10 * z;
    }

    /// `(accepted, revert selector, exec gas, calldata)` of one fixture.
    function _run(uint256 logN, string memory name)
        internal
        returns (bool ok, bytes4 sel, uint256 exec, bytes memory cd)
    {
        bytes memory data = vm.readFileBinary(
            string.concat("test/fixtures/dovetail/dovetail_n", vm.toString(logN), "_", name, ".bin")
        );
        cd = abi.encodeWithSignature("verifyDovetail(bytes)", data);
        address v = _verifier(logN);
        // The call reads `cd` where it lies: a high-level `call(cd)` would first copy it to fresh
        // memory of this (growing) frame inside the measured window.
        uint256 g0;
        uint256 g1;
        assembly {
            g0 := gas()
            ok := call(gas(), v, 0, add(cd, 32), mload(cd), 0, 0)
            g1 := gas()
        }
        exec = g0 - g1;
        uint256 rs;
        assembly { rs := returndatasize() }
        bytes memory ret = new bytes(rs);
        assembly { returndatacopy(add(ret, 32), 0, rs) }
        if (ok) {
            if (ret.length != 32 || abi.decode(ret, (uint256)) != 1) revert Check(string.concat(name, ": bad return"));
        } else if (ret.length >= 4) {
            sel = bytes4(ret);
        }
    }

    function _expect(uint256 logN, string memory name, bytes4 want) internal {
        (bool ok, bytes4 sel, uint256 exec,) = _run(logN, name);
        if (!ok) emit log_string(string.concat("  selector ", vm.toString(uint256(uint32(sel)))));
        bool pass = want == bytes4(0) ? ok : (!ok && sel == want);
        emit log_string(
            string.concat(
                "n", vm.toString(logN), " ", name, ": ", ok ? "accepted" : "refused", " exec ", vm.toString(exec),
                pass ? " (matches Rust)" : " MISMATCH"
            )
        );
        if (!pass) revert Check(string.concat("n", vm.toString(logN), " ", name));
    }

    function test_dovetail_accepts_and_refuses_like_rust() public {
        bytes4 finalMismatch = bytes4(keccak256("SumcheckFinalMismatch()"));
        for (uint256 n = 16; n <= 22; n += 2) {
            _expect(n, "ok", bytes4(0));
            _expect(n, "lift_plus2", finalMismatch);
            _expect(n, "lift_plus_p", bytes4(keccak256("NonCanonical()")));
            _expect(n, "lift_flip_parity_forged", finalMismatch);
            _expect(n, "v_h_flip", bytes4(keccak256("Parity()")));
            _expect(n, "balance_plus1", finalMismatch);
            _expect(n, "weight_plus1", finalMismatch);
            _expect(n, "fastbool_y", finalMismatch);
            _expect(n, "sumcheck_msg", finalMismatch);
            _expect(n, "sumcheck_final", finalMismatch);
            _expect(n, "row_eval", bytes4(keccak256("RowEvalMismatch()")));
            // Rust: Opening(Tail(JlTraceMismatch)); the tail is not part of this contract.
            _expect(n, "tail_u_v", bytes4(0));
        }
    }

    function test_dovetail_gas() public {
        emit log_string("| log N | tx data B | calldata (16/4) | EIP-7623 floor (40/10) | exec | total |");
        for (uint256 n = 16; n <= 22; n += 2) {
            (bool ok,, uint256 exec, bytes memory cd) = _run(n, "ok");
            if (!ok) revert Check("honest proof refused");
            (uint256 std, uint256 floor) = _calldataGas(cd);
            uint256 total = 21000 + (std + exec > floor ? std + exec : floor);
            emit log_string(
                string.concat(
                    "| ", vm.toString(n), " | ", vm.toString(cd.length), " | ", vm.toString(std), " | ",
                    vm.toString(floor), " | ", vm.toString(exec), " | ", vm.toString(total), " |"
                )
            );
        }
    }
}

/// @notice Measurement builds (`emit-outerlab-dovetail-evm <dir> --debug`): stage `k` returns the
///         verifier's registers after its `k`-th part, so the gas of each part is a difference;
///         stage 8 stops at the final check (compare `dovetail_n16_debug.txt`).
contract OuterLabDovetailDebug {
    event log_string(string val);

    DVm internal constant vm = DVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function _hex(uint256 v) internal pure returns (string memory) {
        bytes memory h = "0123456789abcdef";
        bytes memory out = new bytes(16);
        for (uint256 i = 0; i < 16; i++) {
            out[15 - i] = h[v & 15];
            v >>= 4;
        }
        return string(out);
    }

    function test_debug_registers() public {
        address d = address(0xdeb0916);
        vm.etch(d, vm.readFileBinary("artifacts/OuterLabDovetailStage8N16.bin"));
        bytes memory data = vm.readFileBinary("test/fixtures/dovetail/dovetail_n16_ok.bin");
        (bool ok, bytes memory ret) = d.call(abi.encodeWithSignature("verifyDovetail(bytes)", data));
        require(ok, "debug run reverted");
        string[17] memory names = ["", "", "", "xi", "rho", "v", "", "", "", "", "c_sq", "c_eval", "c_zero",
            "final_claim", "sc_final", "weight_at", "aux"];
        for (uint256 r = 3; r <= 17; r++) {
            if (r < 17 && bytes(names[r]).length == 0) continue;
            string memory line = r == 17 ? "lamy" : names[r];
            for (uint256 l = 0; l < 5; l++) {
                uint256 w;
                uint256 off = 32 + 160 * r + 32 * l;
                assembly { w := mload(add(ret, off)) }
                line = string.concat(line, " ", _hex(w));
            }
            emit log_string(line);
        }
        string memory z = "z0";
        for (uint256 l = 0; l < 5; l++) {
            uint256 w;
            uint256 off = 32 + 0x1000 + 32 * l;
            assembly { w := mload(add(ret, off)) }
            z = string.concat(z, " ", _hex(w));
        }
        emit log_string(z);
    }

    function test_stage_gas() public {
        string[8] memory part = ["balance, lift decode, parity", "transcript, xi powers, nibble tables",
            "C'(xi), header, weight", "FastBool norms, seed, y, lambda", "opening sumcheck",
            "DovetailForm weight_at", "FastBool eval_weight_at", "final check inputs"];
        for (uint256 n = 16; n <= 22; n += 2) {
            bytes memory data = vm.readFileBinary(
                string.concat("test/fixtures/dovetail/dovetail_n", vm.toString(n), "_ok.bin"));
            bytes memory cd = abi.encodeWithSignature("verifyDovetail(bytes)", data);
            uint256 prev;
            for (uint256 k = 1; k <= 8; k++) {
                address d = address(uint160(0xdeb1000 + 16 * n + k));
                vm.etch(d, vm.readFileBinary(string.concat("artifacts/OuterLabDovetailStage", vm.toString(k), "N",
                    vm.toString(n), ".bin")));
                uint256 g0;
                uint256 g1;
                bool ok;
                assembly {
                    g0 := gas()
                    ok := call(gas(), d, 0, add(cd, 32), mload(cd), 0, 0)
                    g1 := gas()
                }
                require(ok, "stage reverted");
                emit log_string(string.concat("n", vm.toString(n), " stage ", vm.toString(k), " ", part[k - 1], ": ",
                    vm.toString(g0 - g1 - prev), " (cumulative ", vm.toString(g0 - g1), ")"));
                prev = g0 - g1;
            }
        }
    }
}
