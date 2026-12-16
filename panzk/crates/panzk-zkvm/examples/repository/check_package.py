"""Multi-process regression using the published prime and HOL diamond fixtures."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile


def check(work, binary, repo, policy, head, proofs):
    # The receiver has a pinned snapshot but no DAG history, proofs or groups.
    snapshot = work / "snapshot"
    (snapshot / "releases").mkdir(parents=True)
    shutil.copy(repo / "releases" / head, snapshot / "releases")

    def run(store, *args, reject=False):
        result = subprocess.run(
            [binary, store, policy, *args], capture_output=True, text=True,
            env=dict(os.environ, DSIG_THREADS="2"),
        )
        if result.returncode != int(reject):
            raise RuntimeError(f"{args}: {result.returncode}\n{result.stdout}\n{result.stderr}")
        return result.stdout

    def roundtrip(name, goals, route="whole", sender=repo, sources=proofs, cache=None):
        cache = cache or work / (name + "-cache")
        path = work / name
        result = run(sender, "pack", head, goals, route, cache, path, sources)
        received = run(snapshot, "receive", head, goals, route, cache, path,
                       str(path.stat().st_size))
        assert received == result and f"packet={path.stat().st_size}" in received
        print(name, result.splitlines()[-1])
        return path.read_bytes(), result

    single, result = roundtrip("pair", "pair")
    assert "linked-2026-2033.zolean" in result and "checks=3" in result
    goals = "pair,right"
    whole, result = roundtrip("both", goals)
    assert "join.zolean" in result and "left.zolean" not in result and "checks=4" in result
    # Force the link to measure the loss from optimizing the pair in isolation.
    links = work / "links"
    links.mkdir()
    for file in ["linked-2026-2033.zolean", "right.zolean"]:
        shutil.copy(proofs / file, links)
    forced, _ = roundtrip("forced", goals, sources=links)
    assert len(whole) < len(forced)
    print("joint saving", len(forced) - len(whole))
    coded, _ = roundtrip("coded", goals, "coded")
    assert len(coded) > len(whole)
    # The two parties hold different groups. Neither has a complete checkout.
    split = work / "split"
    shutil.copytree(snapshot, split)
    for directory in ["da", "shard-2"]:
        shutil.copytree(repo / directory, split / directory)
    groups = work / "groups"
    shutil.copytree(repo / "shard-3", groups / "shard-3")
    mixed, result = roundtrip("split-pickup", goals, "auto", sender=split, cache=groups)
    assert len(mixed) < len(whole) and result.count("mode=2") == 2
    # No sidecars or DA are available to this returning sender.
    warm, result = roundtrip("warm", goals, sender=snapshot, sources=snapshot,
                             cache=work / "both-cache")
    assert len(warm) == 42 + 2 * 32 + 4 * 38 and result.count("mode=0") == 4
    # A partial receiver can use the cached link even when join was cheaper cold.
    partial, result = roundtrip("returning", goals, cache=work / "pair-cache")
    assert "linked-2026-2033.zolean" in result and result.count("mode=0") == 3
    assert len(partial) == len(warm) + (proofs / "right.zolean").stat().st_size

    # A damaged optional link cannot eliminate the valid independent join.
    shutil.copytree(proofs, work / "fallback")
    (work / "fallback" / "linked-2026-2033.zolean").write_bytes(b"bad")
    _, result = roundtrip("fallback-pair", "pair", sources=work / "fallback")
    assert "join.zolean" in result
    refused = work / "refused"
    run(repo, "pack", head, goals, "whole", refused, work / "over", proofs,
        str(len(whole) - 1), reject=True)
    assert not (work / "over").exists()

    def reject(data, names=goals, route="whole"):
        path = work / "damaged"
        path.write_bytes(data)
        run(snapshot, "receive", head, names, route, refused, path, reject=True)
        assert not refused.exists(), "invalid plan populated cache"

    reject(warm)  # Missing full receipts.
    reject(mixed, route="auto")  # Missing retained group.
    reject(whole, names="right,pair")
    reject(whole[:-1])
    reject(whole + b"x")
    reject(coded[:-1] + bytes([coded[-1] ^ 1]), route="coded")
    header = 42 + 2 * 32
    end = header + 38 + int.from_bytes(whole[header + 34:header + 38], "big")
    first = whole[header:end]
    reject(whole[:header] + whole[end:])  # Missing premise.
    reject(whole[:header] + whole[end:] + first)  # Forward premise.
    reject(whole[:end] + first + whole[end:])  # Duplicate.
    # Reframe both outputs as a request for only the second. All four
    # receipts are valid, but two are now irrelevant.
    reject(single[:42] + whole[74:], names="right")
    last = len(whole) - (proofs / "join.zolean").stat().st_size - 38
    reject(whole[:last] + bytes([0]) + whole[last+1:])  # Claim the join is closed.
    print("verified fallback, budget, missing cache, target, framing and dependency refusals")


if __name__ == "__main__":
    if len(sys.argv) != 6:
        sys.exit("check_package.py BINARY REPOSITORY POLICY HEAD SIDECARS")
    with tempfile.TemporaryDirectory(prefix="proof-pack-") as directory:
        check(Path(directory), sys.argv[1], Path(sys.argv[2]), sys.argv[3],
              sys.argv[4], Path(sys.argv[5]))
