#!/usr/bin/env bash
# Benchmark private bit tables with custom EVM WHIR schedules. All fixtures stay temporary.
set -euo pipefail
cd "$(dirname "$0")/.."
work=$(mktemp -d)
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
        (ok,) = verifier.call(data);
        require(!ok, "accepted different statements root");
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
forge test --offline -vv
