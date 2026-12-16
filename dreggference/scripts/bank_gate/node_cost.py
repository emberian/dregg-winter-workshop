"""Concrete node pricing, not a verifier. Needs the Lean Zku1SemVmVerifier build."""
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from row_effects import compile_control,local_osaka,transaction_sender,word,sig,VAULT

def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    code = compile_control("""
        // SPDX-License-Identifier: AGPL-3.0-or-later
        pragma solidity ^0.8.30;
        interface Nodes { function binHashNode(uint256,uint256,uint256,bytes calldata)
            external view returns(bytes memory); }
        contract Meter {
            function walk(address target, uint256 n, bytes calldata children) external view returns(bytes memory){
                bytes memory h;
                for(uint256 i=0;i<n;++i) h=Nodes(target).binHashNode(3,7,21+i,children);
                return h;
            }
        }
    ""","Meter")
    case=json.loads((VAULT.parent/"kats/zku1_sub.json").read_text())["node"]
    with local_osaka() as rpc:
        send=transaction_sender(rpc)
        target=send((VAULT.parent/"Zku1SemVmVerifier.init.bin").read_bytes())["contractAddress"]
        meter=send(code)["contractAddress"]
        prefix=sig("walk(address,uint256,bytes)")+word(int(target,16))
        payload=word(96)+word(96)+bytes.fromhex(case["children"][2:])
        def call(n):
            return prefix+word(n)+payload
        digest=bytes.fromhex(rpc("eth_call",{"to":meter,"data":"0x"+call(1).hex()},"latest")[2:])
        assert digest[64:112].hex()==case["digest"][2:]
        gas=[int(send(call(n),meter)["gasUsed"],16) for n in (1,65)]
        print("node KAT passed",gas,"gas per additional call",(gas[1]-gas[0])/64)
if __name__=="__main__":
    main()
