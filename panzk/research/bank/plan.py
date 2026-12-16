"""Plan Run10 evidence for two independently pinned blocks and three ordered reads."""
import argparse
from dataclasses import dataclass
import shutil
import sys
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

from receive import HERE, footer, load
from certified import CLOCK, SYSVAR
from footer import check

ROOT = HERE.parents[2]
PINS = ROOT / "consensus/research/deployment/pins.json"
CAPTURE = ROOT / "consensus/agave/code-opening.json.gz"
FUNDED = ROOT / "dreggference/scripts/bank_gate/measured/path.json"
MEASURED = ROOT / "docs/notes/solana-bank-joint.json"
SCOPE = "3c666f493250e95fc018913b63a08e5544c4aeac38e84545bd7fae2ed9f5c88f"
# Fixture block IDs are receiver inputs. No live finality or chain extension claim.
BLOCKS = {
    "credit": "6c16374ab4d24dcc2ee08f3317d20ee89db54c32c89c11b046ef8e7ec89ef818",
    "expire": "6c7f27c5b1971a532d8f5a2a36dacc63012548d6d19468eee7fccc0b2c4d391a",
}
READS = {"credit": ["credit"], "expire": ["expire", "second"]}


def canonical(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":")).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write(path, value):
    path.write_bytes(canonical(value))
    return path


def policy(path):
    pins = load(path)
    check(digest(canonical(pins)) == SCOPE, "wrong Run10 deployment or funded orders")
    return pins


def jobs(pins, edges, pin, labels=READS):
    anchor = pins["anchor"]
    banks = []
    for label, edge in zip(labels, edges, strict=True):
        for field in ("program", "elf", "version", "genesis"):
            check(edge[field] == anchor[field], "deployment mismatch")
        check(edge["block"] == BLOCKS[label], "wrong bank selection")
        bank, last, _ = footer.extract(edge["slot"], anchor["version"],
                                      bytes.fromhex(BLOCKS[label]), edge["footer"])
        check(last.hex() == edge["last"], "wrong final tick")
        routes = [dict(program=anchor["program"], **pins["policy"][n]) for n in READS[label]]
        check(all(r["slot"] == edge["slot"] for r in routes), "wrong slot")
        banks.append(dict(slot=edge["slot"], block=edge["block"], bank=bank.hex(),
                          last=last.hex(), routes=routes))
    return dict(fragment_sha256=pin, banks=banks)


def issue(binary, directory, pins):
    """Produce in separate processes. No source files needed by the reader."""
    directory.mkdir()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        capture = load(CAPTURE)
        anchor = pins["anchor"]
        check(capture["anchor"] == anchor, "wrong source")
        image = next(bytes.fromhex(v)[45:] for v in capture["blobs"].values()
                     if digest(bytes.fromhex(v)[45:]) == anchor["elf"])
        (tmp / "elf").write_bytes(image)
        reg = directory / "registration.json"
        enrolled = json.loads(subprocess.check_output(
            [binary, "enroll", write(tmp / "anchor", anchor), tmp / "elf", reg]))
        print("registration", enrolled["fragment_sha256"], flush=True)
        edges = [capture[name] for name in READS]
        spec = jobs(pins, edges, enrolled["fragment_sha256"])
        for label, edge, req in zip(READS, edges, spec["banks"], strict=True):
            for row in edge["changes"]:
                for side in ("old", "new"):
                    obj = row[side]
                    if obj:
                        key = obj.pop("data_ref")
                        obj["data"] = capture["blobs"][key]
                        check(digest(bytes.fromhex(obj["data"])) == key, "source digest")
            req["source"] = str(write(tmp / label, edge))
        path = write(tmp / "jobs", spec)
        for mode in ("zero", "general"):
            run(binary, "joint", "prove", mode, reg, path, directory / ("joint-" + mode))
        for label, bank in zip(READS, spec["banks"]):
            write(path, dict(spec, banks=[bank]))
            run(binary, "joint", "prove", "zero", reg, path, directory / ("solo-" + label))
        # Zero specialization must decline a changed interior before proving.
        image = next(r["new"] for r in edges[1]["changes"]
                     if r["new"] and len(r["new"]["data"]) == 2 * 131097)
        image["data"] = image["data"][:2048] + "01" + image["data"][2050:]
        changed = write(tmp / "nonzero", edges[1])
        # Recompute even the changed bank so the refusal must come from the
        # specialization. This synthetic target is never a receiver request.
        bank_hash = subprocess.check_output([binary, "native", changed, "-", "shared"],
                                            text=True, stderr=subprocess.PIPE).strip()
        write(path, dict(spec, banks=[dict(spec["banks"][1], source=str(changed), bank=bank_hash)]))
        reject = subprocess.run([binary, "joint", "prove", "zero", reg, path, tmp / "bad"],
                                capture_output=True)
        check(reject.returncode and b"nonzero interior" in reject.stderr
              and not (tmp / "bad").exists(), "nonzero interior did not disable specialization")
        cert = directory / "certificate"
        run(binary, "subtrees", tmp / "credit", reg, cert)
        for label in READS:
            run(binary, "reuse-export", tmp / label, reg, directory / label, "unused", cert)


def run(*command):
    start = time.monotonic()
    result = subprocess.run(command, capture_output=True)
    if result.returncode:
        raise ValueError(result.stderr.decode()[-500:])
    print(command[1], command[4 if command[1] == "reuse-export" else -1].name,
          round(time.monotonic() - start, 3), "s", file=sys.stderr, flush=True)
    return result.stdout


REG = "bc8793463504623bef3123d9486498c45b146dc9a24783903ed7ec507ff65124"
QROM = "Qrom128"
CLASSICAL = "Classical128"
# Table values from panzk-reuse.md and panzk-recursive-fragment.md.
# Charge each shared item only once per destination.
SIZES = {
    "credit": 251548 + 15912,
    "expire": 294836 + 16659,
    "certificate": 343628 + 1028,
    "other-nine": 339932 + 926,
    "final-chunk": 525032 + 143,
    "index": 135,
    "registration": 3118,
    "checked": 1171,
    "elf": 2382344,
    "pins": 459 + 3299,
}
for label, row in load(MEASURED).items():
    if label in ("joint-general", "joint-zero", "solo-credit", "solo-expire"):
        SIZES[label] = row["proof"] + row["manifest"]


@dataclass(frozen=True)
class Route:
    name: str
    objects: tuple
    profile: str = QROM
    produce: tuple = ()
    issuer_ms: int = 0
    append: bool = False


# Producer state is local, never delivered to a reader. Issuer timings are
# historical observations on different hosts, not used as interchangeable rates.
ROUTES = [
    Route("joint-zero", ("joint-zero",)),
    Route("joint-general", ("joint-general",)),
    Route("issue-zero", ("joint-zero",), produce=("changes", "elf", "zero-spans"), issuer_ms=1080),
    Route("issue-general", ("joint-general",), produce=("changes", "elf"), issuer_ms=3630),
    Route("solo", ("solo-credit", "solo-expire")),
    Route("hybrid", ("credit", "solo-expire", "checked")),
    Route("hybrid-cold", ("credit", "solo-expire", "certificate")),
    Route("reverse", ("solo-credit", "expire", "checked")),
    Route("reverse-cold", ("solo-credit", "expire", "certificate")),
    Route("import", ("credit", "expire", "certificate")),
    Route("reuse", ("credit", "expire", "checked")),
    Route("mixed", ("credit", "expire", "other-nine", "final-chunk", "index"), CLASSICAL),
    Route("continue", ("credit", "expire", "other-nine", "final-chunk", "index"),
          CLASSICAL, ("prefix15", "cv15", "block16"), 37720, True),
]


def rank(sender, receiver, sizes, readers=1, allow_classical=False, append=False,
         budget=None, verified=None):
    """Rank the missing union, after policy and capability checks."""
    check(readers >= 1, "expected at least one reader")
    ranked, refused = [], {}
    for route in ROUTES:
        need = set(route.objects)
        if "registration" not in receiver and "elf" not in receiver:
            need.add("registration")
        missing = need - receiver
        reason = None
        if route.profile == CLASSICAL and not allow_classical:
            reason = "requires explicit Classical128"
        elif route.append != append:
            reason = "different continuation requirement"
        elif "checked" in missing:
            reason = "no reader-controlled checked state"
        elif not set(route.produce) <= sender:
            reason = "missing producer " + ",".join(sorted(set(route.produce) - sender))
        elif verified is not None and route.name not in verified:
            reason = "no accepted packet"
        else:
            produced = {"final-chunk", "index"} if append else (
                set(route.objects) if route.produce else set())
            unavailable = missing - sender - produced
            if unavailable:
                reason = "unavailable " + ",".join(sorted(unavailable))
        if reason:
            refused[route.name] = reason
            continue
        per_reader = sum(sizes[k] for k in missing)
        total = per_reader * readers
        if budget is not None and total > budget:
            refused[route.name] = "over budget"
            continue
        ranked.append(dict(name=route.name, profile=route.profile, deliver=sorted(missing),
                           each=per_reader, total=total, readers=readers,
                           receiver_before_each=sum(sizes[k] for k in receiver | {"pins"}),
                           issuer_ms_once=route.issuer_ms))
    ranked.sort(key=lambda r: (r["total"], r["issuer_ms_once"], r["name"]))
    return dict(ranked=ranked, refused=refused)


def check_records(binary, results, edges):
    expected = load(FUNDED)
    pins = policy(PINS)
    check(expected["genesis"] == pins["anchor"]["genesis"], "wrong funded genesis")
    records = []
    for names, answer, edge in zip(READS.values(), results, edges, strict=True):
        rows = {r["key"]: r for r in edge["changes"]}
        clocks = []
        for i, side in enumerate(("old", "new")):
            clock = rows[CLOCK][side]
            data = bytes.fromhex(clock["data"])
            check(clock["owner"] == SYSVAR and not clock["executable"]
                  and len(data) == 40 and int.from_bytes(data[:8], "little") == edge["slot"] + i - 1,
                  "wrong clock")
            clocks.append(int.from_bytes(data[32:], "little", signed=True))
        nanos = int.from_bytes(bytes.fromhex(edge["footer"]["shreds"][1][1])[46:54], "little")
        check(0 < clocks[0] <= clocks[1] == nanos // 10**9, "freeze time")
        for name, text in zip(names, answer["records"], strict=True):
            record = bytes.fromhex(text)
            order = expected["orders"][name]
            check(len(record) == 197 and record[104:136].hex() == order["intent"], "wrong intent")
            route = pins["policy"][name]
            check(record[145:177].hex() == route["payer"] and record[177:].hex() == route["payee"]
                  and route["outcome"] == ("fill" if record[136] == 1 else "expiry"), "wrong parties")
            item = rows[record[64:96].hex()]
            old, new = item["old"], item["new"]
            check(old["owner"] == pins["anchor"]["program"] and not old["executable"]
                  and old["lamports"] + 1 == new["lamports"] and old["data"] == new["data"]
                  and int.from_bytes(record[137:145], "big") <= clocks[0], "later credit")
            root = subprocess.check_output(
                [binary, "keccak", (b"JSP2REV1/ACCOUNT/v1" + record).hex()], text=True).strip()
            check(root == order["root"], "wrong funded account root")
            records.append(text)
    return digest(canonical(records))


def packet(directory, name):
    path = directory / name
    meta = path / ("ports.json" if name == "certificate" else "manifest.json")
    proof = path / "proof.bin"
    return path, load(meta), proof.stat().st_size + meta.stat().st_size


def verify(binary, directory, pins, cache, controls=False):
    """Read only the pinned deployment, available packets and local state."""
    reg = directory / "registration.json"
    check(digest(reg.read_bytes()) == REG, "wrong registration")
    sizes, accepted, sender = dict(SIZES), {}, set()
    receiver = {"registration"}

    def invoke(*cmd, reject=False):
        result = subprocess.run([binary, *cmd], capture_output=True)
        if reject:
            check(result.returncode != 0 and not result.stdout, "accepted negative control")
        elif result.returncode:
            raise ValueError(result.stderr.decode()[-280:])
        elif result.stdout:
            return json.loads(result.stdout)

    with tempfile.TemporaryDirectory() as scratch:
        tmp = Path(scratch)
        spec = tmp / "request"
        # Each checked single can participate in several plans. Include its
        # authority in the key so a cold admission cannot fake a cache hit.
        singles = {}
        for name, labels in [("joint-zero", READS), ("joint-general", READS),
                             ("solo-credit", ["credit"]), ("solo-expire", ["expire"])]:
            src = cache if cache and (cache / name).is_dir() else directory
            if not (src / name).is_dir():
                continue
            path, edges, sizes[name] = packet(src, name)
            req = jobs(pins, edges, REG, labels)
            mode = "general" if name == "joint-general" else "zero"
            cmd = ("joint", "verify", mode, reg, spec, path)
            write(spec, req)
            answer = invoke(*cmd)
            if len(labels) == 2:
                accepted[name] = check_records(binary, answer, edges)
            else:
                singles[name, None] = (answer[0], edges[0])
            (receiver if src == cache else sender).add(name)
            if controls:
                data = (path / "proof.bin").read_bytes() + (path / "manifest.json").read_bytes()
                check(digest(data) == load(MEASURED)[name]["sha256"], "archived packet changed")
                req["banks"][-1]["routes"][-1]["pin"] = "00" * 32
                write(spec, req)
                invoke(*cmd, reject=True)

        authorities = {}
        if (directory / "certificate").is_dir():
            cert, _, sizes["certificate"] = packet(directory, "certificate")
            invoke("admit-subtrees", cert / "ports.json", cert / "proof.bin", tmp / "cold")
            authorities["certificate"] = tmp / "cold"
            sender.add("certificate")
        if cache and (cache / "checked.json").exists():
            state = cache / "checked.json"
            check("security" not in load(state), "Qrom128-only cache")
            check(digest(state.read_bytes()) ==
                  "954fe6b4a823fbb433f3e4f1cd005fa4ca5229ffabd4ebacd0cb33cfe53e7a11",
                  "unrecognized checked state")
            sizes["checked"] = state.stat().st_size
            authorities["checked"] = state
            receiver.add("checked")
        for label in READS:
            src = cache if cache and (cache / label).is_dir() else directory
            if not (src / label).is_dir():
                continue
            path, edge, sizes[label] = packet(src, label)
            (receiver if src == cache else sender).add(label)
            for authority, state in authorities.items():
                expected = jobs(pins, [edge], REG, [label])["banks"][0]
                local = dict(expected, registration=load(reg), fragment_sha256=REG)
                write(spec, local)
                cmd = ("accept", path / "manifest.json", path / "proof.bin", "cached", spec, state)
                singles[label, authority] = (invoke(*cmd), edge)
                if controls:
                    local["routes"][-1]["pin"] = "00" * 32
                    write(spec, local)
                    invoke(*cmd, reject=True)
        for route in ROUTES:
            if route.profile != QROM or len(route.objects) < 2:
                continue
            left, right, *auth = route.objects
            keys = [(obj, auth[0] if obj in READS else None) for obj in (left, right)]
            if all(k in singles for k in keys):
                results, edges = zip(*(singles[k] for k in keys))
                accepted[route.name] = check_records(binary, results, edges)
    check(len(set(accepted.values())) == 1, "no complete response or routes disagree")
    return accepted, sender, receiver, sizes


def scenarios():
    # Every row refers to the exact same two-bank, three-outcome fixture.
    banks = {"credit", "expire"}
    producer = {"changes", "elf", "zero-spans", "registration"}
    chunk = banks | {"other-nine", "prefix15", "cv15", "block16"}
    registration = {"registration"}
    ready = registration | {"checked", "credit"}
    return {
        "fresh": (producer, registration),
        "general-only": (producer - {"zero-spans"}, registration),
        "lost-elf": (producer - {"elf"}, registration),
        "sealed": (banks | {"certificate"}, registration),
        "cached": (banks, registration | {"checked"}),
        "returning": ({"joint-zero", "expire"}, ready),
        "cold-registration": (banks | {"certificate", "registration"}, set()),
        "local-elf": (banks | {"certificate"}, {"elf"}),
        "recursive": (banks | {"other-nine", "index", "final-chunk"}, registration),
        "append": (chunk, registration),
        "lost-prefix": (chunk - {"prefix15"}, registration),
    }


def tested(binary, directory, pins):
    def reject(fn):
        try:
            fn()
        except ValueError:
            return
        raise ValueError("missed refusal")

    def forecast(case, classical=False, **kwargs):
        sender, receiver = scenarios()[case]
        return rank(sender, receiver, SIZES, allow_classical=classical,
                    append=case in ("append", "lost-prefix"), **kwargs)["ranked"]

    check(not forecast("lost-elf") and not forecast("lost-prefix", True), "lost producer")
    check(not forecast("append") and not forecast("recursive"), "profile")
    check(forecast("append", True)[0]["total"] == 1445123, "append coverage")
    check(forecast("fresh")[0]["name"] == "issue-zero", "zero route")
    check(forecast("general-only")[0]["name"] == "issue-general", "missing zero eligibility")
    check(forecast("cold-registration")[0]["each"] == 926729, "registration")
    check(forecast("local-elf")[0]["each"] == 923611, "local enrollment")
    check(forecast("sealed", readers=2)[0]["total"] == 1847222, "reader count")
    check(not forecast("sealed", budget=923610), "packet ceiling")
    check(forecast("cached")[0]["each"] == 578955, "warm import")

    accepted, sender, receiver, sizes = verify(binary, directory, pins, None, controls=True)
    cold = rank(sender, receiver, sizes, verified=accepted)
    check([x["each"] for x in cold["ranked"]] ==
          [324366, 413838, 574059, 920055, 922271, 923611], "cold choice")

    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        wrong = load(PINS)
        wrong["anchor"]["stake"] += 1
        reject(lambda: policy(write(tmp / "wrong", wrong)))
        edges = load(directory / "joint-zero/manifest.json")
        reject(lambda: jobs(pins, edges[::-1], REG))
        edges[1]["footer"]["prefix"][0] = "00" * 20
        reject(lambda: jobs(pins, edges, REG))
        cert = directory / "certificate"
        state = tmp / "checked.json"
        run(binary, "admit-subtrees", cert / "ports.json", cert / "proof.bin", state)
        shutil.copytree(directory / "credit", tmp / "credit")
        # This sender has no ELF, bank sources, certificate or first bank packet.
        isolated = tmp / "sealed"
        isolated.mkdir()
        for name in ("joint-zero", "expire"):
            shutil.copytree(directory / name, isolated / name)
        shutil.copy(directory / "registration.json", isolated)
        seen, sender, receiver, sizes = verify(binary, isolated, pins, tmp, controls=True)
        warm = rank(sender, receiver, sizes, verified=seen)
        check([r["each"] for r in warm["ranked"]] == [311495, 324366], "warm choice")
        check(set(seen.values()) == set(accepted.values()), "changed response")
        shutil.copytree(directory / "solo-expire", isolated / "solo-expire")
        seen, sender, receiver, sizes = verify(binary, isolated, pins, tmp)
        hybrid = rank(sender, receiver, sizes, verified=seen)
        check([r["each"] for r in hybrid["ranked"]] == [307939, 311495, 324366], "hybrid")
        # A classical cache is inadmissible even at an otherwise valid hit.
        bad = dict(load(state), security=CLASSICAL)
        write(state, bad)
        reject(lambda: verify(binary, isolated, pins, tmp))
        # Exercise Rust's restore policy independently of the planner.
        manifest = tmp / "credit/manifest.json"
        req = jobs(pins, [load(manifest)], REG, ["credit"])["banks"][0]
        req.update(registration=load(directory / "registration.json"), fragment_sha256=REG)
        result = subprocess.run([binary, "accept", manifest, tmp / "credit/proof.bin",
                                 "cached", write(tmp / "policy", req), state], capture_output=True)
        check(result.returncode and not result.stdout and b"classical recursion" in result.stderr,
              "Rust restored a forbidden profile")
    print(json.dumps(dict(cold=cold["ranked"], returning=warm["ranked"], hybrid=hybrid["ranked"], records=accepted), indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=HERE / "target/release/bank-xof")
    parser.add_argument("--pins", type=Path, default=PINS)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--forecast", choices=scenarios())
    modes.add_argument("--issue", type=Path, help="produce fresh fixture packets in a new directory")
    modes.add_argument("--verify", type=Path, help="verify and rank supplied packets")
    modes.add_argument("--test", type=Path, help="run controls on an issued directory")
    parser.add_argument("--cache", type=Path, help="receiver-controlled directory for --verify")
    parser.add_argument("--allow-classical", action="store_true", help="forecasts only")
    parser.add_argument("--readers", type=int, default=1)
    parser.add_argument("--max-bytes", type=int)
    args = parser.parse_args()
    pins = policy(args.pins)
    binary = args.binary.resolve()
    if args.cache and not args.verify:
        parser.error("--cache requires --verify")
    if args.allow_classical and not args.forecast:
        parser.error("the live verifier here requires Qrom128")
    if args.issue:
        return issue(binary, args.issue, pins)
    if args.test:
        return tested(binary, args.test, pins)
    if args.forecast:
        sender, receiver = scenarios()[args.forecast]
        sizes, accepted = SIZES, None
    else:
        accepted, sender, receiver, sizes = verify(binary, args.verify, pins, args.cache)
    result = rank(sender, receiver, sizes, args.readers, args.allow_classical,
                  args.forecast in ("append", "lost-prefix"), args.max_bytes, accepted)
    print(json.dumps(dict(scope=SCOPE, forecast=args.forecast, accepted=accepted,
                          sender=sorted(sender), receiver=sorted(receiver), **result), indent=2))
    if not result["ranked"]:
        sys.exit("no eligible plan")


if __name__ == "__main__":
    main()
