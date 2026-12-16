"""Fund the local Exit2 pool, replay the browser proof, measure withdrawal."""
import hashlib
import secrets
import subprocess
import json
from pathlib import Path

from p3_exit_ordinary import schedule
from p3_native_jaune import compile_programs
from row_effects import local_osaka, transaction_sender, word

SOURCES = ["P3Wide", "P3NativeRing", "P3ExitRing", "P3ExitTranscript", "P3Merkle",
           "P3NativeFold", "P3ExitConstraints", "P3ExitPCS", "P3NativeOrdinary",
           "P3ExitOrdinary", "P3ExitRegular", "P3ExitAir", "ExitVault"]
NAMES = ["vault", "ring", "transcript", "merkle", "fold", "constraints", "pcs", "regular",
         "book", "ordinary", "air"]


def compile_pool(rpc, plan):
    # Pin the circuit graph, never the payment, leaf or destination.
    expected = "dc8283dfd60f518c8b692e98af6c4e3342573dba0ff6dd642249ef8e6d871152"
    if hashlib.sha256(plan.read_bytes()).hexdigest() != expected:
        raise ValueError("unexpected Exit2 wiring graph")
    sender = rpc("eth_accounts")[0]
    start = int(rpc("eth_getTransactionCount", sender, "latest"), 16)
    assert start + len(NAMES) <= 128
    addresses = {}
    for nonce, name in enumerate(NAMES, start):
        encoded = "0xd694" + sender[2:] + f"{nonce or 128:02x}"
        addresses[name] = int(rpc("web3_sha3", encoded)[-40:], 16)
    book, ordinary = schedule(plan, addresses["book"])
    programs = {
        "vault": "ExitVault.prog {air} {pcs}".format(**addresses),
        "ring": "P3ExitRing.prog",
        "transcript": "P3ExitTranscript.prog {ring}".format(**addresses),
        "merkle": "P3Merkle.exit1",
        "fold": "P3NativeFold.exit1",
        "constraints": "P3ExitConstraints.prog",
        "pcs": "P3ExitPCS.prog {ring} {transcript} {merkle} {fold} {constraints} false".format(**addresses),
        "regular": "P3ExitRegular.prog",
        "book": book,
        "ordinary": ordinary,
        "air": "P3ExitAir.prog {regular} {ordinary}".format(**addresses),
    }
    return addresses, compile_programs(SOURCES, programs)


def packet(folder):
    def read(name):
        return (folder / name).read_bytes()
    request = read("request")
    data = read("calldata.bin")
    if len(request) != 168 or data != request + read("body.bin"):
        raise ValueError("browser calldata differs from native reconstruction")
    return data


def exercise(rpc, addresses, programs, root, env):
    browser = root / "funded"
    browser.mkdir()
    send = transaction_sender(rpc)
    relay = transaction_sender(rpc, account=1)
    setup = {}
    for name in NAMES:
        init, runtime = programs[name]
        assert 0 < len(runtime) <= 24576
        receipt = send(init)
        addr = receipt["contractAddress"]
        assert int(addr, 16) == addresses[name]
        assert rpc("eth_getCode", addr, "latest") == "0x" + runtime.hex()
        addresses[name] = addr
        setup[name] = int(receipt["gasUsed"], 16)
    vault = addresses["vault"]

    def call(name, data=b""):
        out = rpc("eth_call", {"to": addresses[name], "gas":"0x1000000",
                               "data": "0x" + data.hex()}, "latest")
        return bytes.fromhex(out[2:])

    def balance(address):
        return int(rpc("eth_getBalance", address, "latest"), 16)

    def status():
        out = call("vault")
        assert len(out) == 96
        return int.from_bytes(out[:32],"big"), int.from_bytes(out[32:64],"big"), out[64:]

    def refuse(data):
        receipt = relay(data, vault, success=False)
        assert not receipt["logs"]
        return int(receipt["gasUsed"], 16)

    assert status() == (0, 0, bytes(32))
    # The browser generates a new synthetic owner and keeps its key. The
    # driver supplies one public deposit salt, amount and payout address.
    script = Path(__file__).resolve().parents[1] / "web/scripts/p3-exit-funded.mjs"
    cmd = ["node", script, root / "exit.wasm", browser]
    amount = 739
    recipient = "0x" + secrets.token_hex(20)
    salt = secrets.token_bytes(32)
    owner_slot = secrets.randbelow(7)
    deposits_gas = []
    leaves = []
    with subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env) as proc:
        try:
            owner = bytes.fromhex(json.loads(proc.stdout.readline())["owner"])
            assert len(owner) == 32
            for i in range(7):
                note = owner + salt if i == owner_slot else secrets.token_bytes(64)
                tx = send(note, vault, value=amount if i == owner_slot else 1)
                deposits_gas.append(int(tx["gasUsed"], 16))
                event, = tx["logs"]
                assert event["address"] == vault and int(event["topics"][1], 16) == i
                leaves.append(event["topics"][2])
                assert status()[:2] == (i + 1, balance(vault))
            request = dict(vault=vault, amount=amount, destination=recipient, salt="0x"+salt.hex(),
                           leaves=leaves, root="0x"+status()[2].hex())
            proc.stdin.write(json.dumps(request) + "\n")
            proc.stdin.flush()
            stats = json.loads(proc.stdout.readline())
            assert proc.wait(timeout=30) == 0
        finally:
            if proc.poll() is None:
                proc.terminate()
    print("browser",stats,flush=True)
    subprocess.run([root / "exit","verify",browser],check=True,env=env)
    data = packet(browser)
    nf = data[64:96]
    assert data[144:164].hex() == recipient[2:] and nf != bytes(32)
    assert int.from_bytes(data[128:144], "little") == amount
    assert status() == (7, amount + 6, data[32:64])
    print("deposit root matches", data[32:64].hex(), flush=True)
    reading = call("air", data[:2768])
    assert reading == (browser / "wire.bin").read_bytes()[:536] + data[2744:2768]
    print("outer reading matches", flush=True)
    assert call("pcs", reading + data[2768:] + data[:168]) == word(1)
    print("opening accepted", flush=True)
    # A later deposit moves the active root. The old proof remains independently spendable.
    later = send(secrets.token_bytes(64), vault, value=1)
    before = status()
    assert before[:2] == (8, amount + 7) and before[2] != data[32:64]
    start = balance(recipient)
    offsets = [0,32,64,96,128,144,164,168,200,1688,2719,2744,2768,
               2768+3160,2768+3160+3624,2768+3160+3624+11136,len(data)-1]
    for pos in offsets:
        changed = bytearray(data)
        changed[pos] ^= 1
        refuse(changed)
    refuse(data[:-1])
    refuse(data + bytes(32))
    assert call("vault",nf) == word(0) and before == status() and balance(recipient) == start
    # In a disposable snapshot, give the destination a reverting fallback.
    # This exercises failure after the verifier has accepted and the vault
    # has marked the nullifier. The transaction must roll both writes back.
    snapshot = rpc("evm_snapshot")
    rpc("anvil_setCode", recipient, "0x5f5ffd")
    assert rpc("eth_getCode", recipient, "latest") == "0x5f5ffd"
    rejected_payout = refuse(data)
    assert call("vault", nf) == word(0) and before == status()
    assert balance(recipient) == start and balance(vault) == amount + 7
    assert rpc("evm_revert", snapshot)
    assert rpc("eth_getCode", recipient, "latest") == "0x"
    paid = relay(data,vault)
    assert balance(recipient)-start == amount and balance(vault) == 7
    assert status() == (8,7,before[2]) and call("vault",nf) == word(1)
    event, = paid["logs"]
    assert event["address"] == vault and event["topics"][1] == "0x" + nf.hex()
    assert int(event["topics"][2], 16) == int(recipient, 16)
    assert int(event["data"], 16) == amount
    replay = refuse(data)
    assert balance(recipient)-start == amount and balance(vault) == 7
    gas = int(paid["gasUsed"],16)
    zeros = data.count(0)
    intrinsic = 21000 + 16*len(data) - 12*zeros
    floor = 21000 + 40*len(data) - 30*zeros
    assert floor <= gas <= 2**24
    trace = rpc("debug_traceTransaction",paid["transactionHash"],{"tracer":"callTracer"})
    calls = {}
    def account(frame):
        for child in frame.get("calls",[]):
            name = next((n for n,a in addresses.items() if child["to"].lower()==a), "payment")
            calls[name] = calls.get(name,0) + int(child["gasUsed"],16)
            account(child)
    account(trace)
    # The children of AIR and PCS already appear in those two subtotals.
    vault_gas = gas - intrinsic - calls["air"] - calls["pcs"]
    assert vault_gas > 0 and calls["ordinary"] >= calls["book"]
    return dict(profile="Exit2",setup=setup, funding=deposits_gas, laterGas=int(later["gasUsed"],16), browser=stats, paidWei=amount, remainingWei=7,
                historicalRoot=True, rejectedPayoutGas=rejected_payout, changedInputs=len(offsets)+2, replayGas=replay,
                bytes=len(data), zeros=zeros, floor=floor, intrinsic=intrinsic,
                gas=gas, vaultAndCallGas=vault_gas, inclusiveCallGas=calls)


def run(root, env):
    if not __debug__:
        raise RuntimeError("run with receipt checks enabled")
    with local_osaka() as rpc:
        sender = rpc("eth_accounts")[0]
        rpc("anvil_setNonce", sender, hex(1 + secrets.randbelow(100)))
        addresses, programs = compile_pool(rpc, root / "plan.json")
        return exercise(rpc, addresses, programs, root, env)
