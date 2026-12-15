#!/usr/bin/env bash
# Benchmark private bit tables with custom EVM WHIR schedules.
set -euo pipefail
keep=0
if [[ ${1:-} == --keep-output ]]; then
    keep=1
    shift
fi
if (( $# )); then
    echo "usage: scripts/whir-capacity.sh [--keep-output]" >&2
    exit 2
fi
scratch=$(cd "${TMPDIR:-/tmp}" && pwd -P)
cd "$(dirname "$0")/.."
cleanup() {
    if (( keep )); then
        echo "Retained benchmark directory $work" >&2
    else
        rm -r -- "$work" </dev/null
    fi
}
work=$(mktemp -d "$scratch/whir-capacity.XXXXXXXX")
trap cleanup EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM
echo "Benchmark directory $work"
cargo run --locked --profile test -j 2 -p dsig-whir --example whir_capacity -- "$work/artifacts"

cat > "$work/Capacity.lean" <<LEAN
import Dreggference.Evm.WhirKeccakVerifier
open Dreggference.Evm.WhirKeccak
def plans : List Kat.Profile := [
$(cat "$work/artifacts/profiles.txt")]
#guard plans.all profileFits
#guard plans.all fun p => vkOf p == p.vk
def main (args : List String) : IO Unit := do
  match (whirKeccakProgFor plans).compile with
  | .error e => throw (IO.userError e)
  | .ok code =>
    IO.println s!"runtime bytes {code.size}"
    IO.FS.writeBinFile args.head! code
LEAN
(cd dreggference/lean && lake env lean --run "$work/Capacity.lean" "$work/artifacts/Capacity.bin")
cp dreggference/evm/foundry.toml "$work/"
cd "$work"
mkdir test src
cat > test/Capacity.t.sol <<'SOL'
// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;
interface Vm {
    function etch(address, bytes calldata) external;
    function readFileBinary(string calldata) external view returns(bytes memory);
}
// A changed statements root may produce false or one of the WHIR
// verifier's transcript failures. An unrelated revert (including an
// empty return on exhaustion) is not evidence of refusal.
function refused(bool ok, bytes memory ret) pure returns (bool) {
    if (ok) return ret.length == 32 && abi.decode(ret, (uint256)) == 0;
    if (ret.length != 4) return false;
    bytes4 err = bytes4(ret);
    return err == bytes4(keccak256("ProofOfWork()"))
        || err == bytes4(keccak256("QueryCount()"))
        || err == bytes4(keccak256("MerkleSiblings()"))
        || err == bytes4(keccak256("MerkleRoot()"))
        || err == bytes4(keccak256("FinalFold()"))
        || err == bytes4(keccak256("FinalClaim()"));
}
contract RefusalTest {
    error ProofOfWork();
    function answer(bool verdict) external pure returns (bool) { return verdict; }
    function decline() external pure { revert ProofOfWork(); }
    function test_refusal_conventions() public view {
        (bool ok, bytes memory ret) = address(this).staticcall(abi.encodeCall(this.decline, ()));
        require(refused(ok, ret), "expected WHIR error");
        (ok, ret) = address(this).staticcall(abi.encodeCall(this.answer, (false)));
        require(refused(ok, ret), "expected false");
        (ok, ret) = address(this).staticcall(abi.encodeCall(this.answer, (true)));
        require(!refused(ok, ret), "true is success");
        require(!refused(false, "") && !refused(true, ""), "empty output");
        require(!refused(false, hex"deadbeef") && !refused(true, abi.encode(uint256(2))), "bad output");
    }
}
contract Capacity {
    event log_named_uint(string key, uint256 val);
    Vm constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address constant verifier = address(0x57484952);
    function setUp() public {
        vm.etch(verifier, vm.readFileBinary("artifacts/Capacity.bin"));
    }
    function measure(bytes calldata fixture) external {
        bytes memory data = abi.encodeWithSignature("verifyReceipt(bytes32,bytes32,bytes)",
            bytes32(fixture[:32]),bytes32(fixture[32:64]),fixture[64:]);
        uint256 g = gasleft();
        (bool ok, bytes memory ret) = verifier.call(data);
        uint256 exec = g - gasleft();
        require(ok && abi.decode(ret, (bool)), "proof rejected");
        uint256 tokens;
        for (uint256 i = 0; i < data.length; ++i) tokens += data[i] == 0 ? 1 : 4;
        emit log_named_uint("ABI bytes",data.length);
        emit log_named_uint("exec",exec);
        emit log_named_uint("calldata",4*tokens);
        emit log_named_uint("floor",10*tokens);
        emit log_named_uint("total",21000 + (exec + 4*tokens > 10*tokens ? exec + 4*tokens : 10*tokens));
        data[36] ^= 0x01;
        (ok, ret) = verifier.call(data);
        require(refused(ok, ret), "different statements root did not produce a verified refusal");
    }
    function test_primary() public { this.measure(vm.readFileBinary("artifacts/n20.bin")); }
    function test_late() public { this.measure(vm.readFileBinary("artifacts/late.bin")); }
}
SOL
if [[ ${WHIR_BRIDGE:-0} == 1 ]]; then
    ln -s n15.bin artifacts/late.bin
else
    ln -s n16.bin artifacts/late.bin
fi
forge test --offline -j 2 -vv
