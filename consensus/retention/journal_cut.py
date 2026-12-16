"""Interrupt only our own scratch journal fixture on each side of replacement.

Pass the cargo-built node library test executable and an optional existing
scratch parent on the filesystem to check. Linux only. Timing misses fail
the exercise. This checks process interruption, not power loss.
"""
import argparse
import os
from pathlib import Path
import signal
import subprocess
import tempfile
import time

TEST = "defense_journal::tests::measure_defense_compaction"
HEADER = 26
COUNT = 8192


def check(binary, parent, after):
    with tempfile.TemporaryDirectory(dir=parent) as tmp:
        root = Path(tmp).resolve()
        with subprocess.Popen(
            [binary, "--exact", TEST, "--ignored"],
            env=dict(os.environ, TMPDIR=str(root)), stdout=subprocess.DEVNULL,
        ) as child:
            deadline = time.monotonic() + 120

            def pending():
                if child.poll() is not None or time.monotonic() > deadline:
                    raise RuntimeError("missed the replacement window")

            try:
                while not (paths := list(root.glob("*/worker.defenses"))):
                    pending()
                    time.sleep(0.001)
                path, = paths
                with path.open("rb") as original:
                    inode = os.fstat(original.fileno()).st_ino
                    while not list(path.parent.glob(".defense-compact-*")):
                        pending()
                        time.sleep(0.0005)
                    if after:
                        while path.stat().st_ino == inode:
                            pending()
                    child.kill()
                    if child.wait() != -signal.SIGKILL:
                        raise RuntimeError("fixture ended before interruption")
                    before = original.read()
            finally:
                if child.poll() is None:
                    child.kill()
                    child.wait()

        width, remainder = divmod(len(before) - HEADER, COUNT)
        if remainder or width <= 0:
            raise RuntimeError("expected complete equal-width fixture frames")
        # Odd frames were issued one slot later than the even frames.
        expected = before
        if after:
            expected = before[:HEADER] + b"".join(
                before[HEADER+i*width:HEADER+(i+1)*width] for i in range(1, COUNT, 2)
            )
        if path.read_bytes() != expected:
            raise RuntimeError("published bytes disagree or interruption missed its window")
        stages = list(path.parent.glob(".defense-compact-*"))
        print("after rename" if after else "during staging",
              len(expected), "published bytes exact,", len(stages), "temporary files", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("parent", type=Path, nargs="?")
    args = parser.parse_args()
    for side in (False, True):
        check(args.binary.resolve(), args.parent, side)
