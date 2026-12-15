"""Compare single-payer bundles to separate transactions on a fresh Prague Anvil.

Run with Python 3 and Foundry after emitting DreggFiVault.bin. Includes intrinsic
gas and calldata. The last leaf tests publication of a one-note tail at every
batch size. "direct" uses the immediate selector on the last deposit of each
group. "separate" adds a commit transaction. "bundle" funds the entire group
in one transaction. Each published snapshot must agree with per-note publication.
"""

import hashlib
import json
from pathlib import Path
import socket
import subprocess
import time
import urllib.request


EVM = Path(__file__).resolve().parents[1] / "evm"


def command(*args):
    return subprocess.check_output(args, cwd=EVM, text=True).strip()


def word(i):
    return f"{i:064x}"


def item(index):
    salt = hashlib.sha256(word(index).encode()).hexdigest()[:48] + "0" * 16
    return hashlib.sha256(salt.encode()).hexdigest(), salt, 1_000_000 + index


def bench(port, bundle_code, vault_code):
    def rpc(method, *params):
        request = urllib.request.Request(
            f"http://127.0.0.1:{port}",
            data=json.dumps(dict(jsonrpc="2.0", id=1, method=method, params=params)).encode(),
            headers={"Content-Type": "application/json"},
        )
        with urllib.request.urlopen(request, timeout=5) as response:
            result = json.load(response)
        if "error" in result:
            raise RuntimeError(result["error"])
        return result["result"]

    for _ in range(100):
        try:
            sender = rpc("eth_accounts")[0]
            break
        except OSError:
            time.sleep(0.05)
    else:
        raise RuntimeError("Anvil did not start")

    def send(to, data, value=0):
        tx = {"from": sender, "to": to, "data": data, "gas": "0x500000", "value": hex(value)}
        tx_hash = rpc("eth_sendTransaction", tx)
        for _ in range(100):
            receipt = rpc("eth_getTransactionReceipt", tx_hash)
            if receipt:
                if receipt["status"] != "0x1":
                    raise RuntimeError(receipt)
                return int(receipt["gasUsed"], 16)
            time.sleep(0.01)
        raise RuntimeError(f"No receipt for {tx_hash}")

    def selector(signature):
        return command("cast", "sig", signature)

    helper = "0x" + "91" * 20
    rpc("anvil_setCode", helper, bundle_code)
    init = selector("initialize(bytes32,address,address,bytes32,bytes32,uint64)")
    init += "".join(map(word, [123, 456, 789, 1, 2, 3600]))
    deposit = selector("depositEth(bytes32,bytes32,bytes24)")
    commit = selector("commitRoot()")
    immediate = selector("depositEthAndCommit(bytes32,bytes32,bytes24)")
    bundle = selector("bundle(address,(bytes32,bytes24,uint128)[])")
    getters = list(map(selector, ["nextLeafIndex()", "committedLeafCount()", "currentRoot()"]))
    roots = {}

    print("mode      size    first group    gas/leaf (leaves 64..127)    one-note tail")
    for group, mode in enumerate(["direct", "bundle", "separate"]):
        for size in [1, 2, 4, 8, 16, 32, 64]:
            vault = "0x" + f"{size + 64 * group:02x}" * 20
            rpc("anvil_setCode", vault, vault_code)
            send(vault, init)
            costs = []
            for start in range(0, 129, size):
                end = min(start + size, 129)
                items = [item(n) for n in range(start, end)]
                if mode == "bundle":
                    data = bundle + word(int(vault, 16)) + word(64) + word(len(items))
                    data += "".join(o + s + word(v) for o, s, v in items)
                    gas = send(helper, data, sum(v for _, _, v in items))
                else:
                    gas = 0
                    for i, (owner, salt, value) in enumerate(items):
                        publish = mode == "direct" and i == len(items) - 1
                        fn = immediate if publish else deposit
                        gas += send(vault, fn + owner + word(0) + salt, value)
                    if mode == "separate":
                        gas += send(vault, commit)
                costs.append(gas)
                nxt, count, root = (
                    int(rpc("eth_call", {"to": vault, "data": fn}, "latest"), 16)
                    for fn in getters
                )
                if nxt != end or count != end or root != roots.setdefault(end, root):
                    raise RuntimeError(f"Snapshot mismatch after {end} deposits")
            steady = sum(costs[64 // size : -1]) / 64
            print(f"{mode:8} {size:5} {costs[0]:14} {steady:28.1f} {costs[-1]:16}")


if __name__ == "__main__":
    command("forge", "build", "--offline", "test/DepositBundle.sol")
    artifact = json.loads((EVM / "out/DepositBundle.sol/DepositBundle.json").read_text())
    code = artifact["deployedBytecode"]["object"]
    runtime = (EVM / "artifacts/DreggFiVault.bin").read_bytes()
    with socket.socket() as sock:
        sock.bind(("127.0.0.1", 0))
        port = sock.getsockname()[1]
    with subprocess.Popen(
        ["anvil", "--host", "127.0.0.1", "--port", str(port), "--hardfork", "prague", "--silent"],
        stdout=subprocess.DEVNULL,
    ) as node:
        try:
            bench(port, code, "0x" + runtime.hex())
        finally:
            node.terminate()
