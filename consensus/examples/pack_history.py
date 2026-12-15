"""Pack the local experiment, including its WASM verifier, into one offline file."""
from base64 import b64encode
from pathlib import Path
import argparse
import json

parser = argparse.ArgumentParser()
parser.add_argument("capture", type=Path)
parser.add_argument("wasm", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
reader = args.capture / "reader"
archive = args.capture / "archive"
paths = {0: reader/"tip", 1: reader/"paid", 2: reader/"unfilled",
         3: archive/"fill", 4: archive/"gap",
         **{i: archive/str(i) for i in range(11, 75)}}


def encode(path):
    return b64encode(path.read_bytes()).decode("ascii")


page = Path(__file__).with_name("history.html").read_text()
with args.output.open("x") as out:
    out.write(page.replace("/*ARCHIVE*/", json.dumps({k: encode(p) for k, p in paths.items()}))
                  .replace("/*WASM*/", json.dumps(encode(args.wasm))))
