"""Compile a chain-pinned S03 deployment, rehearse it, and check public receipts.

There is no signing path. All transaction submissions go to a new local Anvil.
The remote reader only fetches public data and requests unsigned gas estimates.
"""
import argparse
import hashlib
import json
import re
import subprocess
import time
from pathlib import Path

from p3_native_air import hash256, key
from p3_native_jaune import NAMES, bundle
from p3_profile import PROFILES
from row_effects import compile_control, local_osaka, sig
from row_osaka import word

BOOTSTRAP = Path(__file__).resolve().parents[1] / "evm/script/PaymentBootstrap.sol"
DISABLED = b"DreggFi/S03/no-cross-chain-fill/v1"
INITIALIZE = "initialize(bytes32,address,address,bytes32,bytes32,uint64)"
NETWORKS = (31337, 11155111)
RATE = 8


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binary(value):
    return bytes.fromhex(value.removeprefix("0x"))


def prefixed(data):
    return "0x" + data.hex()


def digest(data):
    return prefixed(hash256(data))


def computed(sender, nonce):
    return subprocess.check_output(
        ["cast", "compute-address", sender, "--nonce", str(nonce)], text=True
    ).split()[-1].lower()


def words(values):
    return b"".join(word(v if isinstance(v, int) else int(v, 16)) for v in values)


def create_plan(chain, deployer, nonce, rate, *, atomic=False):
    require(type(atomic) is bool and (not atomic or chain == 31337), "atomic publication is local only")
    require(chain in NETWORKS and rate == RATE, "unsupported chain or wallet profile")
    require(re.fullmatch("0x[0-9a-fA-F]{40}", deployer) and int(deployer, 16), "bad deployer")
    require(0 <= nonce < 2**53 - 12, "bad first nonce")
    deployer = deployer.lower()
    addrs = [computed(deployer, nonce + i) for i in range(len(NAMES))]
    bootstrap = computed(deployer, nonce + len(NAMES))
    vault = computed(bootstrap, 1)
    profile = PROFILES[rate]
    programs = bundle(profile, folded=True, pool=vault, addresses=addrs, joint=False,
                      salted=True, delivery=True, chain_id=chain, include_vault=True, atomic=atomic)
    require(len(NAMES) == 11 and NAMES[-1] == "router"
            and [p["name"] for p in programs] == [*NAMES, "vault"],
            "unexpected compiler output order")
    vk = prefixed(key(profile, True, salted=True))
    pool = digest(b"DreggFi/S03/payment/v1" + binary(vk))
    scope = digest(b"DRGPOOL5/EVM/SCOPE/v1" + chain.to_bytes(8, "big") + binary(vault) + binary(pool))
    pins = []
    txs = []

    def pin(program, address):
        code = binary(program["runtime"])
        require(0 < len(code) <= 24576, "runtime exceeds EIP-170")
        pins.append(dict(name=program["name"], address=address, runtimeHash=digest(code)))

    def deploy(program, address):
        pin(program, address)
        require(len(binary(program["init"])) <= 49152, "initcode exceeds EIP-3860")
        txs.append(dict(**pins[-1], nonce=nonce + len(txs), data=program["init"]))

    child = programs.pop()
    for program, address in zip(programs, addrs, strict=True):
        deploy(program, address)
    code = compile_control(BOOTSTRAP.read_text(), "PaymentBootstrap")
    # ABI (static Plan, bytes): the child is created by the bootstrap, whose
    # nonce starts at 1, rather than by a thirteenth deployer transaction.
    fields = [chain, vault, digest(binary(child["runtime"])), pool, vk,
              *addrs, *(p["runtimeHash"] for p in pins)]
    init = binary(child["init"])
    code += words([*fields, (len(fields) + 1) * 32, len(init)]) + init + bytes(-len(init) % 32)
    deploy(dict(name="bootstrap", init=prefixed(code), runtime="0x5f5ffd"), bootstrap)
    pin(child, vault)
    return dict(chainId=chain, deployer=deployer, nonce=nonce, rate=rate, profile="DWWP3S03",
                vault=vault, verifier=addrs[-1], spendVkDigest=vk, scope=scope,
                poolId=pool, contracts=pins, txs=txs, **({"atomicPublication": True} if atomic else {}))


def check_fields(rpc, plan, block):
    vault = plan["vault"]
    bridge = plan["txs"][-1]["address"]
    expected = {"MAX_LEAVES": 4**16, "poolId": plan["poolId"], "poolScope": plan["scope"],
                "proofVerifier": plan["verifier"], "spendVkDigest": plan["spendVkDigest"],
                "spineBridge": bridge, "coreceiptFillVkDigest": digest(DISABLED),
                "finalityGracePeriod": 0}
    for name, value in expected.items():
        call = dict(to=vault, data=prefixed(sig(name + "()")))
        require(rpc("eth_call", call, block) == prefixed(words([value])), f"{name} mismatch")
    for pin in plan["contracts"]:
        actual = rpc("eth_getCode", pin["address"], block)
        require(digest(binary(actual)) == pin["runtimeHash"], f"{pin['name']} code hash mismatch")
    # The registered router must answer its actual callback selector on
    # this chain. It has no authority outside a verified vault invocation.
    data = sig("verifyReceipt(bytes32,bytes32,bytes)") + words([plan["spendVkDigest"], 0, 96, 0])
    answer = rpc("eth_call", dict(to=plan["verifier"], data=prefixed(data)), block)
    require(answer == prefixed(word(0)), "unexpected receipt callback")


def check_receipt(rpc, plan, tx_hash):
    require(int(rpc("eth_chainId"), 16) == plan["chainId"], "wrong chain")
    receipt = rpc("eth_getTransactionReceipt", tx_hash)
    require(receipt and receipt["transactionHash"] == tx_hash and int(receipt["status"], 16) == 1,
            "missing or failed bootstrap")
    last = plan["txs"][-1]
    require((receipt.get("contractAddress") or "").lower() == last["address"], "wrong bootstrap")
    tx = rpc("eth_getTransactionByHash", tx_hash)
    require(tx and tx["to"] is None and tx["from"].lower() == plan["deployer"]
            and tx["input"] == last["data"] and int(tx["value"], 16) == 0
            and int(tx["nonce"], 16) == last["nonce"] and tx["blockHash"] == receipt["blockHash"],
            "wrong deployment transaction")
    block = receipt["blockNumber"]
    check_fields(rpc, plan, block)
    require(rpc("eth_getBlockByNumber", block, False)["hash"] == receipt["blockHash"],
            "deployment block changed")
    fields = {k: v for k, v in plan.items() if k not in ("txs", "totalGas", "totalGasLimit")}
    return dict(**fields, deploymentBlock=int(block, 16), deploymentHash=receipt["blockHash"],
                deploymentTx=tx_hash)


def must_revert(rpc, request, reason=None):
    try:
        rpc("eth_call", request, "latest")
    except RuntimeError as err:
        message = str(err).lower()
        if "revert" in message and (not reason or prefixed(sig(reason)) in message):
            return
        raise
    raise ValueError("expected call to revert")


def rehearse(plan):
    sender = plan["deployer"]
    chain = plan["chainId"]
    with local_osaka() as rpc:
        rpc("anvil_setChainId", chain)
        rpc("anvil_impersonateAccount", sender)
        rpc("anvil_setBalance", sender, hex(10**18))
        rpc("anvil_setNonce", sender, hex(plan["nonce"]))
        for tx in plan["txs"]:
            request = {"from": sender, "gas": hex(2**24), "nonce": hex(tx["nonce"]), "data": tx["data"]}
            if tx["name"] == "bootstrap":
                # A different router at the predicted address must prevent creation.
                snapshot = rpc("evm_snapshot")
                rpc("anvil_setCode", plan["verifier"], "0x5f5ffd")
                must_revert(rpc, request)
                require(rpc("evm_revert", snapshot), "failed to restore verifier")
            tx_hash = rpc("eth_sendTransaction", request)
            for _ in range(150):
                receipt = rpc("eth_getTransactionReceipt", tx_hash)
                if receipt:
                    break
                time.sleep(.02)
            require(receipt and int(receipt["status"], 16) == 1
                    and receipt["contractAddress"].lower() == tx["address"], f"{tx['name']} failed")
            tx["gasUsed"] = int(receipt["gasUsed"], 16)
            tx["gas"] = tx["gasUsed"] * 6 // 5 + 25000
            require(tx["gas"] <= 2**24, "transaction exceeds Osaka gas cap")
        check_receipt(rpc, plan, tx_hash)
        disabled = plan["txs"][-1]["address"]
        initializer = sig(INITIALIZE) + words([plan["poolId"], plan["verifier"], disabled,
                                               plan["spendVkDigest"], digest(DISABLED), 0])
        vault = plan["vault"]
        must_revert(rpc, dict(to=vault, data=prefixed(initializer)), "InvalidConfig()")
        must_revert(rpc, dict(to=disabled, data="0x"))
        # Check the restricted selector table, not merely a reverted malformed
        # argument inside one of the full vault's other state transitions.
        for selector in ("0x28337375", "0x919d990c"):  # escrow, ERC20 deposit
            must_revert(rpc, dict(to=vault, data=selector), "InvalidConfig()")
        must_revert(rpc, dict(to=vault, data="0x5db45e00"), "InvalidPayment()")
        # A deposit followed by publication works in a single call. eth_call
        # discards the trial so that the manifest always describes a fresh pool.
        deposit = sig("depositEthAndCommit(bytes32,bytes32,bytes24)") + words([1, 0, 1 << 64])
        result = rpc("eth_call", dict(to=vault, data=prefixed(deposit), value="0x1"), "latest")
        require(len(binary(result)) == 96 and binary(result)[:32] == word(0),
                "first deposit did not publish")
        rpc("anvil_setChainId", next(x for x in NETWORKS if x != chain))
        callback = sig("verifyReceipt(bytes32,bytes32,bytes)") + words([plan["spendVkDigest"], 0, 96, 0])
        must_revert(rpc, dict(to=plan["verifier"], data=prefixed(callback)))
    plan["totalGas"] = sum(tx["gasUsed"] for tx in plan["txs"])
    plan["totalGasLimit"] = sum(tx["gas"] for tx in plan["txs"])
    return plan


def reader(url):
    def rpc(method, *params):
        require(method in {"eth_chainId", "eth_call", "eth_getBlockByNumber", "eth_getCode",
                           "eth_getTransactionCount", "eth_estimateGas",
                           "eth_getTransactionReceipt", "eth_getTransactionByHash"}, "read-only RPC")
        body = json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params))
        result = json.loads(subprocess.check_output([
            "curl", "-qfsS", "--retry", "2", "--max-time", "15", "--proto", "=http,https",
            "-H", "Content-Type: application/json", "-d", body, "--url", url,
        ]))
        require("result" in result, f"{method} failed: {result.get('error')}")
        return result["result"]

    return rpc


def estimate_next(rpc, plan):
    """Estimate the exact next CREATE against live rules, without editing the plan."""
    chain = int(rpc("eth_chainId"), 16)
    require(chain in NETWORKS and chain == plan["chainId"], "wrong chain")
    sender = plan["deployer"]
    nonce = int(rpc("eth_getTransactionCount", sender, "pending"), 16)
    index = nonce - plan["nonce"]
    require(0 <= index < len(plan["txs"]), "pending nonce is outside this plan")
    tx = plan["txs"][index]
    require(tx["nonce"] == nonce and tx["address"] == computed(sender, nonce), "wrong CREATE")
    request = {"from": sender, "nonce": hex(nonce), "data": tx["data"], "value": "0x0"}
    # The local Osaka limit can be substantially below just the target
    # network's code-storage charge. Do not pass it as an estimation cap.
    gas = int(rpc("eth_estimateGas", request, "pending"), 16)
    require(gas > 0 and int(rpc("eth_getTransactionCount", sender, "pending"), 16) == nonce,
            "invalid estimate or pending nonce changed")
    return dict(chainId=chain, deployer=sender, name=tx["name"], nonce=nonce,
                address=tx["address"], estimatedGas=gas, localOsakaGas=tx["gasUsed"])


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="command", required=True)
    plan_cli = sub.add_parser("plan", help="link, simulate and write an unsigned plan")
    plan_cli.add_argument("--chain-id", type=int, required=True, choices=NETWORKS)
    plan_cli.add_argument("--deployer", required=True)
    plan_cli.add_argument("--nonce", type=int, required=True)
    plan_cli.add_argument("--rate", type=int, default=RATE, choices=[RATE])
    plan_cli.add_argument("--atomic", action="store_true", help="publish delivered notes in the same transaction on local Osaka")
    plan_cli.add_argument("--output", type=Path, required=True)
    estimate = sub.add_parser("estimate", help="estimate the next pending CREATE on the target RPC")
    estimate.add_argument("directory", type=Path)
    estimate.add_argument("--rpc", required=True)
    verify = sub.add_parser("verify", help="rebuild the plan and verify the final constructor receipt")
    verify.add_argument("directory", type=Path)
    verify.add_argument("--rpc", required=True)
    verify.add_argument("--tx-hash", required=True, help="transaction hash for the last CREATE")
    args = cli.parse_args()
    if args.command == "estimate":
        plan = json.loads((args.directory / "plan.json").read_text())
        print(json.dumps(estimate_next(reader(args.rpc), plan)))
        return
    if args.command == "plan":
        path = args.output / "plan.json"
        args.output.mkdir(parents=True, exist_ok=True)
        require(not path.exists(), "choose a new output directory")
        obj = rehearse(create_plan(args.chain_id, args.deployer, args.nonce, args.rate, atomic=args.atomic))
        print(f"Osaka rehearsal completed in {obj['totalGas']:,} gas "
              f"({obj['totalGasLimit']:,} with margins)")
        if obj["chainId"] != 31337:
            print("Local Osaka gas limits only. Estimate each CREATE on Sepolia before signing.")
    else:
        path = args.directory / "ethereum-deployment.json"
        require(re.fullmatch("0x[0-9a-fA-F]{64}", args.tx_hash), "bad bootstrap transaction hash")
        plan = json.loads((args.directory / "plan.json").read_text())
        expected = rehearse(create_plan(plan["chainId"], plan["deployer"], plan["nonce"], plan["rate"],
                                        atomic=plan.get("atomicPublication", False)))
        require(plan == expected, "plan differs from a clean build and local rehearsal")
        obj = check_receipt(reader(args.rpc), plan, args.tx_hash.lower())
        print(f"Verified all {len(obj['contracts'])} contracts at {obj['deploymentBlock']}")
    data = (json.dumps(obj, indent=2) + "\n").encode()
    with path.open("xb") as out:
        out.write(data)
    print(f"Vault {obj['vault']} on chain {obj['chainId']}")
    print(f"{hashlib.sha256(data).hexdigest()}  {path}")
