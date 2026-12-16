"""Run10 proof experiment. Osaka checks certificates and footers, Rust checks Slab.
No gate accepts a native verdict or disburses funds in this experiment.
"""

import argparse
import gzip
import hashlib
import json
import subprocess as sp
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
B = HERE / "target/release/bank-xof"
GATE = ROOT / "dreggference/scripts/bank_gate"
sys.path[:0] = [str(GATE), str(GATE.parent)]
import fast_cert, bank_footer, price_packets
from row_effects import compile_control, local_osaka, transaction_sender, word, sig
from certified import CLOCK, SYSVAR


def write(path, obj):
    path.write_text(json.dumps(obj, separators=(",", ":")))
    return str(path)


def blob(x):
    return word(len(x)) + x + bytes(-len(x) % 32)


def deploy(rpc, anchor):
    send = transaction_sender(rpc)

    def install(name, args=b""):
        code = compile_control((GATE / (name + ".sol")).read_text(), name)
        return send(code + args)["contractAddress"]

    cert = install("FastCert", word(32) + blob(fast_cert.key(anchor)))
    footer = install("BankFooter")

    def call(to, data):
        return bytes.fromhex(
            rpc("eth_call", dict(to=to, data="0x" + data.hex()), "latest")[2:]
        )

    def check(edge, requests):
        for k in ("genesis", "program", "version", "elf"):
            assert anchor[k] == edge[k]
        slot = edge["slot"]
        assert all(
            req["genesis"] == anchor["genesis"] and req["slot"] == slot
            for req in requests
        )
        head = bytes.fromhex(edge["block"]) + word(slot)
        assert call(
            cert,
            sig("verify(bytes32,uint64,bytes)")
            + head
            + word(96)
            + blob(fast_cert.pack(edge)),
        ) == word(1)
        opening = bank_footer.pack(edge)
        answer = call(
            footer,
            sig("verify(bytes32,uint64,uint16,bytes)")
            + head
            + word(anchor["version"])
            + word(128)
            + blob(opening),
        )
        assert len(answer) == 96 and answer[32:64].hex() == edge["last"]
        (clock,) = [r for r in edge["changes"] if r["key"] == CLOCK]
        for i, side in enumerate(("old", "new")):
            image = clock[side]
            data = bytes.fromhex(image["data"])
            assert image["owner"] == SYSVAR and not image["executable"]
            assert (
                len(data) == 40 and int.from_bytes(data[:8], "little") == slot - 1 + i
            )
        before = int.from_bytes(
            bytes.fromhex(clock["old"]["data"])[32:], "little", signed=True
        )
        now = int.from_bytes(data[32:], "little", signed=True)
        assert 0 < before <= now == int.from_bytes(answer[64:], "big")
        return dict(
            slot=slot,
            block=edge["block"],
            bank=answer[:32].hex(),
            last=edge["last"],
            routes=[dict(program=anchor["program"], **r) for r in requests],
        )

    return check


def command(op, mode, reg, jobs, packet):
    return [B, "joint", op, mode, reg, jobs, packet]


def enroll(trusted):
    fixture = ROOT / "consensus/agave/code-opening.json.gz"
    pins = json.loads((ROOT / "consensus/research/deployment/pins.json").read_bytes())
    source = json.loads(gzip.decompress(fixture.read_bytes()))
    a = pins["anchor"]
    # Registration is chosen by the receiver from the locally pinned ELF.
    elf = next(
        bytes.fromhex(s)[45:]
        for s in source["blobs"].values()
        if hashlib.sha256(bytes.fromhex(s)[45:]).hexdigest() == a["elf"]
    )
    trusted.mkdir()
    private = trusted / "source"
    private.mkdir()
    (private / "image").write_bytes(elf)
    reg = trusted / "registration.json"
    enrolled = json.loads(
        sp.check_output(
            [B, "enroll", write(private / "anchor", a), private / "image", reg]
        )
    )
    write(trusted / "pinned.json", enrolled)


def produce(d, trusted, keccak=False):
    fixture = ROOT / "consensus/agave/code-opening.json.gz"
    pins = json.loads((ROOT / "consensus/research/deployment/pins.json").read_bytes())
    source = json.loads(gzip.decompress(fixture.read_bytes()))
    a = pins["anchor"]
    reg = trusted / "registration.json"
    enrolled = json.loads((trusted / "pinned.json").read_bytes())
    d.mkdir()
    private = d / "producer"
    private.mkdir()
    jobs = []
    for name in ("credit", "expire"):
        edge = source[name]
        for row in edge["changes"]:
            for side in ["old", "new"]:
                img = row[side]
                if img:
                    ref = img.pop("data_ref")
                    img["data"] = source["blobs"][ref]
                    assert hashlib.sha256(bytes.fromhex(img["data"])).hexdigest() == ref
        names = [name] if name == "credit" else ["expire", "second"]
        jobs.append(
            dict(
                source=write(private / name, edge),
                routes=[dict(program=a["program"], **pins["policy"][n]) for n in names],
                **{k: edge[k] for k in ("slot", "block", "bank", "last")},
            )
        )
    for mode, indices, label in cases(keccak):
        spec = write(
            private / "jobs",
            dict(
                banks=[jobs[i] for i in indices],
                fragment_sha256=enrolled["fragment_sha256"],
            ),
        )
        sp.run(command("prove", mode, reg, spec, d / label), check=True)


CASES = [
    ("zero", [0, 1], "joint-zero"),
    ("general", [0, 1], "joint-general"),
    ("zero-local", [0, 1], "joint-zero-local"),
    ("zero", [0], "solo-credit"),
    ("zero", [1], "solo-expire"),
]


def cases(keccak):
    for shape, indices, label in CASES:
        yield ("keccak-" if keccak else "") + shape, indices, label
    if keccak:
        yield "keccak-full-zero", [0, 1], "joint-explicit"
        yield "keccak-zero", [1, 0], "joint-reversed"


def check_result(result, edge, req):
    records = result["records"]
    rows = {r["key"]: r for r in edge["changes"]}
    parent = int.from_bytes(
        bytes.fromhex(rows[CLOCK]["old"]["data"])[32:], "little", signed=True
    )
    for text, r in zip(records, req["routes"], strict=True):
        record = bytes.fromhex(text)
        assert (
            len(record) == 197
            and record[145:177].hex() == r["payer"]
            and record[177:].hex() == r["payee"]
        )
        assert ("fill" if record[136] == 1 else "expiry") == r["outcome"]
        assert int.from_bytes(record[137:145], "big") <= parent
        item = rows[record[64:96].hex()]
        old, new = item["old"], item["new"]
        assert (
            old["owner"] == r["program"]
            and not old["executable"]
            and old["data"] == new["data"]
        )
        assert old["lamports"] + 1 == new["lamports"]


def receive(d, trusted, keccak=False, trace=None):
    from copy import deepcopy
    import tempfile

    a = json.loads((trusted / "pinned.json").read_bytes())
    pins = json.loads((ROOT / "consensus/research/deployment/pins.json").read_bytes())
    assert all(a[k] == v for k, v in pins["anchor"].items())
    reg = trusted / "registration.json"
    assert hashlib.sha256(reg.read_bytes()).hexdigest() == a["fragment_sha256"]
    accepted = {}
    reference = json.loads((GATE / "measured/path.json").read_bytes())["orders"]
    stats = {}
    with local_osaka() as rpc, tempfile.TemporaryDirectory() as scratch:
        if trace:
            trace.mkdir()
        check = deploy(rpc, a)
        dest = rpc("eth_accounts")[7]
        assert rpc("eth_getCode", dest, "latest") == "0x"
        send = transaction_sender(rpc)
        work = Path(scratch)
        for mode, indices, label in cases(keccak):
            packet = d / label
            proof = (packet / "proof.bin").read_bytes()
            meta = (packet / "manifest.json").read_bytes()
            edges = json.loads(meta)
            names = [["credit"], ["expire", "second"]]
            requests = [
                check(edge, [pins["policy"][n] for n in names[i]])
                for i, edge in zip(indices, edges, strict=True)
            ]
            jobs = dict(banks=requests, fragment_sha256=a["fragment_sha256"])
            path = work / "requests"
            write(path, jobs)
            cmd = command("verify", mode, reg, path, packet)
            if trace and label in ("joint-zero", "joint-explicit", "joint-reversed"):
                cmd.append(trace / label)
            output = sp.run(
                cmd,
                check=True,
                capture_output=True,
            )
            results = json.loads(output.stdout)
            for i, e, r, v in zip(indices, edges, requests, results, strict=True):
                check_result(v, e, r)
                for record, name in zip(v["records"], names[i], strict=True):
                    preimage = b"JSP2REV1/ACCOUNT/v1" + bytes.fromhex(record)
                    assert (
                        rpc("web3_sha3", "0x" + preimage.hex())[2:]
                        == reference[name]["root"]
                    )
                    assert record[208:272] == reference[name]["intent"]
                assert accepted.setdefault(i, v) == v
            # Measure transport only. This account has no verifier code.
            data = proof + meta
            charge = int(send(data, dest)["gasUsed"], 16)
            assert charge == 21000 + 40 * len(data) - 30 * data.count(0)
            # The two 2048-byte child vectors precede one SPO2 frame.
            frames = price_packets.inspect(proof[(len(indices) - 1) * 2048 :], False)
            stats[label] = dict(
                proof=len(proof),
                manifest=len(meta),
                floor=charge,
                sha256=hashlib.sha256(data).hexdigest(),
                **frames,
            )
            print(label, stats[label], output.stderr.decode(), flush=True)

            if len(indices) == 2:

                def refuse(tag, manifest=edges, wire=proof, expect=jobs, policy=mode):
                    write(path, expect)
                    write(work / "manifest.json", manifest)
                    (work / "proof.bin").write_bytes(wire)
                    cmd = command("verify", policy, reg, path, work)
                    if keccak and trace and policy == mode:
                        cmd.append(work / "failed-trace")
                    p = sp.run(cmd, capture_output=True)
                    assert not (work / "failed-trace").exists(), tag
                    assert p.returncode and not p.stdout, tag
                    return p.stderr.decode()

                for j in (0, 2047, 2048, 4095, len(proof) - 1):
                    bad = bytearray(proof)
                    bad[j] ^= 1
                    refuse("altered output or opening", wire=bad)
                refuse("trailing bytes", wire=proof + b"!")
                refuse("missing bank", manifest=edges[:1])
                refuse("wrong order", manifest=edges[::-1])
                refuse(
                    "independent proofs",
                    wire=(d / "solo-credit/proof.bin").read_bytes()
                    + (d / "solo-expire/proof.bin").read_bytes(),
                )
                bad = deepcopy(jobs)
                bad["banks"][1]["routes"][-1]["pin"] = "00" * 32
                refuse("wrong last funded request", expect=bad)
                bad = deepcopy(edges)
                before = bad[1]["changes"][0]["new"]
                before["lamports"] += 3
                error = refuse("changed second row under original bank", manifest=bad)
                print("second-bank change", error[-160:])
                assert "invalid" in error or "failed" in error
                shape = mode.removeprefix("keccak-").removeprefix("full-")
                prefix = mode.removesuffix(shape)
                refuse(
                    "wrong schedule",
                    policy=prefix + ("general" if shape == "zero" else "zero"),
                )
                other = shape if keccak else "keccak-" + shape
                wrong_suite = refuse("wrong suite", policy=other)
                if keccak:
                    assert "invalid" in wrong_suite, wrong_suite
                bad = deepcopy(jobs)
                bad["fragment_sha256"] = "00" * 32
                refuse("different registration", expect=bad)
                bad = deepcopy(jobs)
                bad["banks"][1] = bad["banks"][0]
                refuse(
                    "duplicate bank",
                    manifest=[edges[0], edges[0]],
                    wire=proof[:2048] * 2 + proof[4096:],
                    expect=bad,
                )
                print("15 negative controls refused with no output", flush=True)
    return accepted, stats


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("enroll", "produce", "receive"))
    parser.add_argument("trusted", type=Path)
    parser.add_argument("--report", type=Path)
    parser.add_argument(
        "--keccak",
        action="store_true",
        help="experimental KECCAK256 transcript and roots",
    )
    parser.add_argument(
        "--trace", type=Path, help="new directory for successful public replays"
    )
    parser.add_argument("dir", type=Path, nargs="?")
    args = parser.parse_args()
    if args.trace and not (args.action == "receive" and args.keccak):
        parser.error("--trace requires receive --keccak and the evm-trace feature")
    if args.action == "enroll":
        enroll(args.trusted)
    elif args.dir is None:
        parser.error("packet directory required")
    elif args.action == "produce":
        produce(args.dir, args.trusted, args.keccak)
    else:
        results, stats = receive(args.dir, args.trusted, args.keccak, args.trace)
        print("Matched all three Run10 intent IDs and singleton roots")
        if args.report:
            with args.report.open("x") as f:
                json.dump(stats, f, indent=2)
                f.write("\n")
