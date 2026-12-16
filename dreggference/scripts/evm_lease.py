"""Prepare an unsigned inference escrow plan. All sends target fresh local Anvil.

The optional post-deployment check uses a read-only RPC. Verify the
escrow creation transaction, both deployed runtimes and all terms.
"""
import argparse
import json
import re
import time
from pathlib import Path

from evm_payment import NETWORKS, binary, computed, digest, prefixed, reader, require, words
from row_effects import compile_control, local_osaka, sig

ROOT = Path(__file__).resolve().parents[1]


def deployment(plan):
    """Compare deployment bytes and terms independently of the gas schedule."""
    fields = {k: v for k, v in plan.items() if k not in ("txs", "totalGas", "totalGasLimit")}
    fields["txs"] = [{k: v for k, v in tx.items() if k not in ("gas", "gasUsed")} for tx in plan["txs"]]
    return fields


def verify(rpc, plan, tx_hash):
    require(int(rpc("eth_chainId"), 16) == plan["chainId"], "unexpected deployment chain")
    receipt = rpc("eth_getTransactionReceipt", tx_hash)
    creation = plan["txs"][-1]
    require(receipt and receipt["transactionHash"] == tx_hash and receipt["status"] == "0x1"
            and (receipt.get("contractAddress") or "").lower() == plan["escrow"], "failed or missing escrow")
    tx = rpc("eth_getTransactionByHash", tx_hash)
    require(tx and tx["to"] is None and tx["from"].lower() == plan["deployer"]
            and tx["input"] == creation["data"] and int(tx["value"], 16) == 0
            and int(tx["nonce"], 16) == creation["nonce"] and tx["blockHash"] == receipt["blockHash"],
            "unexpected escrow deployment")
    block = receipt["blockNumber"]
    for pin in plan["contracts"]:
        code = rpc("eth_getCode", pin["address"], block)
        require(digest(binary(code)) == pin["runtimeHash"], f"{pin['name']} runtime mismatch")
    for name in ("worker", "workerOwner", "weiPerTick", "p12", "modelSha256"):
        request = dict(to=plan["escrow"], data=prefixed(sig(name + "()")))
        expected = int(plan[name]) if name == "weiPerTick" else plan[name]
        require(rpc("eth_call", request, block) == prefixed(words([expected])), f"{name} mismatch")
    require(rpc("eth_getBlockByNumber", block, False)["hash"] == receipt["blockHash"], "block changed")
    return dict(deploymentTx=tx_hash, deploymentBlock=int(block, 16), deploymentHash=receipt["blockHash"],
                **{k: v for k, v in plan.items() if k not in ("txs", "totalGas", "totalGasLimit")})


def rehearse(chain, deployer, nonce, worker, price):
    require(chain in NETWORKS and 0 <= nonce < 2**53 - 2, "bad chain or nonce")
    for address in (deployer, worker):
        require(re.fullmatch("0x[0-9a-fA-F]{40}", address) and int(address, 16), "invalid address")
    deployer, worker = deployer.lower(), worker.lower()
    require(deployer != worker and 0 < price < 2**252, "check worker independence and price")
    p12, escrow = (computed(deployer, nonce + n) for n in range(2))
    pins = json.loads((ROOT / "web/src/flows/service-pins.json").read_text())
    owner, model = ("0x" + pins[k] for k in ("worker_owner", "model_sha256"))
    init = (ROOT / "evm/artifacts/Zku1SemVmVerifier.init.bin").read_bytes()
    lease = compile_control((ROOT / "evm/script/InferenceLease.sol").read_text(), "InferenceLease")
    lease += words([p12, worker, owner, model, price])
    plan = dict(chainId=chain, deployer=deployer, nonce=nonce, worker=worker, workerOwner=owner,
                weiPerTick=str(price), modelSha256=model, p12=p12, escrow=escrow, contracts=[], txs=[])
    with local_osaka() as rpc:
        rpc("anvil_setChainId", chain)
        rpc("anvil_impersonateAccount", deployer)
        rpc("anvil_setBalance", deployer, hex(10**18))
        rpc("anvil_setNonce", deployer, hex(nonce))
        for name, address, code in (("p12", p12, init), ("escrow", escrow, lease)):
            request = {"from": deployer, "nonce": hex(nonce), "data": prefixed(code), "gas": hex(2**24)}
            tx_hash = rpc("eth_sendTransaction", request)
            for _ in range(150):
                receipt = rpc("eth_getTransactionReceipt", tx_hash)
                if receipt:
                    break
                time.sleep(.02)
            require(receipt and receipt["status"] == "0x1"
                    and receipt["contractAddress"].lower() == address, f"{name} deployment failed")
            runtime_hash = digest(binary(rpc("eth_getCode", address, "latest")))
            pin = dict(name=name, address=address, runtimeHash=runtime_hash)
            gas = int(receipt["gasUsed"], 16)
            plan["contracts"].append(pin)
            plan["txs"].append(dict(**pin, nonce=nonce, data=request["data"],
                                    gasUsed=gas, gas=gas * 6 // 5 + 25000))
            nonce += 1
        verify(rpc, plan, tx_hash)
    plan["totalGas"] = sum(tx["gasUsed"] for tx in plan["txs"])
    plan["totalGasLimit"] = sum(tx["gas"] for tx in plan["txs"])
    return plan


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="action", required=True)
    build = sub.add_parser("plan")
    build.add_argument("--chain-id", type=int, choices=NETWORKS, required=True)
    build.add_argument("--deployer", required=True)
    build.add_argument("--nonce", type=int, required=True)
    build.add_argument("--worker", required=True)
    build.add_argument("--wei-per-tick", type=int, required=True)
    build.add_argument("--output", type=Path, required=True)
    check = sub.add_parser("verify")
    check.add_argument("directory", type=Path)
    check.add_argument("--rpc", required=True)
    check.add_argument("--tx-hash", required=True)
    args = cli.parse_args()
    if args.action == "plan":
        obj = rehearse(args.chain_id, args.deployer, args.nonce, args.worker, args.wei_per_tick)
        print("Gas figures use local Osaka rules. Estimate each creation on the target chain before publishing.")
        args.output.mkdir(parents=True, exist_ok=True)
        path = args.output / "plan.json"
    else:
        plan = json.loads((args.directory / "plan.json").read_text())
        require(re.fullmatch("0x[0-9a-fA-F]{64}", args.tx_hash), "invalid deployment hash")
        rebuilt = rehearse(plan["chainId"], plan["deployer"], plan["nonce"], plan["worker"], int(plan["weiPerTick"]))
        require(deployment(plan) == deployment(rebuilt), "plan differs from fresh rehearsal")
        obj = verify(reader(args.rpc), rebuilt, args.tx_hash.lower())
        path = args.directory / "inference-deployment.json"
    with path.open("x") as out:
        out.write(json.dumps(obj, indent=2) + "\n")
    print(path, obj["contracts"])


if __name__ == "__main__":
    main()
