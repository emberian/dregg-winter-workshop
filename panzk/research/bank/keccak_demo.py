"""Fresh Run10 bank proofs through both suites and signed local Osaka packet checks."""

from pathlib import Path
import json
import shutil
import sys
import joint_demo as joint
import bank_packet


def run(root):
    root.mkdir()
    enrolled = root / "enrolled"
    joint.enroll(enrolled)
    receiver = root / "receiver"
    receiver.mkdir()
    for f in ("registration.json", "pinned.json"):
        shutil.copy(enrolled / f, receiver / f)
    for suite in ("native", "keccak"):
        keccak = suite == "keccak"
        out = root / (suite + "-out")
        packets = root / suite
        joint.produce(out, enrolled, keccak)
        for _, _, label in joint.cases(keccak):
            shutil.copytree(out / label, packets / label)
    receive(root, root / "replays")


def receive(root, trace):
    receiver = root / "receiver"
    answers = []
    report = {}
    for suite in ("native", "keccak"):
        keccak = suite == "keccak"
        packets = root / suite
        result, stats = joint.receive(
            packets, receiver, keccak, trace if keccak else None
        )
        report[suite] = stats
        answers.append(result)
    assert answers[0] == answers[1] and len(answers[0]) == 2
    for _, indices, label in joint.CASES:
        a, b = (root / s / label for s in ("native", "keccak"))
        assert (a / "manifest.json").read_bytes() == (b / "manifest.json").read_bytes()
        n = 2048 * len(indices)
        assert (a / "proof.bin").read_bytes()[:n] == (b / "proof.bin").read_bytes()[:n]
    report["replay_bytes"] = {
        f.name: (f / "tape.bin").stat().st_size for f in sorted(trace.iterdir())
    }
    report["osaka"] = {}
    for label in ("joint-zero", "joint-reversed"):
        result = bank_packet.exercise(
            receiver / "registration.json", root / "keccak" / label, trace / label
        )
        assert result["packet_sha256"] == report["keccak"][label]["sha256"]
        report["osaka"][label] = result
    with (root / "results.json").open("x") as out:
        json.dump(report, out, indent=2)
        out.write("\n")
    print(
        "Both suites agree on all records. Both packet orders matched the Rust frames."
    )
    print(root / "results.json")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    run(Path(sys.argv[1]))
