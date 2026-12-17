"""Run the entire issue-five rehearsal with a disposable local host."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from time import monotonic

from .kernel import canonical
from .rehearsal import DEFAULT


def run(out, taps):
    os.umask(0o077)
    if out.exists():
        raise SystemExit("Choose a fresh output directory")
    with tempfile.TemporaryDirectory(prefix="private-press-") as tmp:
        root = Path(tmp)
        (root / "taps").write_bytes(canonical(taps))
        for phase, expected in (("found", 74), ("succeed", 0), ("read", 0)):
            start = monotonic()
            inputs = [tmp, phase] if phase != "read" else [
                str(root / "reader"), phase, (root / "pin").read_text()]
            status = subprocess.run([sys.executable, "-B", "-m", "community_press.rehearsal",
                                     *inputs]).returncode
            if status != expected:
                raise SystemExit(f"{phase} exited {status}, expected {expected}")
            print(f"{phase} exited {status} in {monotonic()-start:.3f}s", flush=True)
        out.mkdir(parents=True)
        for name in ("issue.json", "river.wav"):
            shutil.copyfile(root / "reader" / "public" / name, out / name)
        page = (out / "issue.json").read_text().replace("<", "\\u003c")
        reader = Path(__file__).with_name("reader.html").read_text()
        marker = "edit(sample.slice());"
        if reader.count(marker) != 1:
            raise ValueError("unknown reader version")
        (out / "issue.html").write_text(reader.replace(marker,
            marker + "\nload(" + page + ').catch(()=>announce("Invalid edition"));'))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--taps", type=Path, help="musician's JSON tap array")
    args = parser.parse_args()
    run(args.output, json.loads(args.taps.read_text()) if args.taps else DEFAULT)
