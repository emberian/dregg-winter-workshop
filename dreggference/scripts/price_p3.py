"""Price the upstream Plonky3 binary Keccak example. No payment or EVM verifier."""
import argparse
import json
import os
from pathlib import Path
import subprocess

REV = "0d803737b681774186cd283b1fd2d8e493655c82"
DEFAULT = Path(__file__).resolve().parents[2]/"docs/notes/p3-binary-whir.json"
CASES = [(11, rate, "johnson", 112, 104, fold)
         for rate in (2, 3, 4) for fold in (2, 3, 4)] + [
    (11, 2, "unique-decoding", 112, 104, 4),
    (11, 4, "johnson", 112, 104, 5),
    (11, 5, "johnson", 112, 104, 4),
    (11, 4, "johnson", 136, 127, 4),
]


def measure(exe, case):
    n, rate, regime, term, bits, fold = map(str, case)
    cmd = [exe, "--format", "json", "--objective", "keccak-f-permutations",
           "--log-trace-length", n, "--pcs", "whir", "--field", "gf64-gf192",
           "--whir-regime", regime, "--whir-term-security-bits", term,
           "--security-bits", bits, "--log-inv-rate", rate, "--folding", fold,
           "--merkle-arity", "2", "--whir-max-queries", "4096",
           "--whir-max-proof-bytes", "16777216", "--whir-max-grinding-bits", "20"]
    return json.loads(subprocess.check_output(cmd, env=dict(
        os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="2", RUST_LOG="error")))


def display(samples):
    print("log-rate fold regime term   proof B   prove ms  verify ms   P3 bits   40 gas/B")
    for case, sample in zip(CASES, samples, strict=True):
        n, rate, regime, term, bits, fold = case
        if ((sample["rows"], sample["width"]) != (1 << n, 1625)
                or sample["fields"] != "gf64-gf192" or sample["hash"] != "keccak-256"
                or sample["pcs"] != "whir" or sample["whir"]["regime"] != regime
                or sample["whir"]["term_security_bits"] != term or not sample["security_bits"] >= bits):
            raise ValueError(f"measurement does not match expected case {case}")
        size = sample["proof_bytes"]
        print(f"{rate:8} {fold:4} {regime:15} {term} {size:8} "
              f"{1000*sample['prove_seconds']:9.2f} {1000*sample['verify_seconds']:9.2f} "
              f"{sample['security_bits']:9.2f} {size*40:10,d}")
    print("Last column assumes all nonzero bytes. Excludes tx base, ABI, verifier and effects.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--replay", type=Path, help="Check and display a saved measurement")
    parser.add_argument("--revision", help="Operator-declared upstream git revision for a fresh run")
    source.add_argument("--exe", type=Path, help="Run an already-built prove_hash_binary example")
    parser.add_argument("--save", type=Path, help="Write fresh results to a new file")
    args = parser.parse_args()
    if args.revision is not None and (not args.exe or args.revision != REV):
        parser.error(f"--revision requires --exe and the pinned upstream revision {REV}")
    if args.exe:
        if args.save and not args.revision:
            parser.error("saving fresh measurements requires --revision from the upstream build")
        samples = [measure(args.exe.resolve(), case) for case in CASES]
        data = dict(revision=args.revision, cases=CASES, samples=samples)
    else:
        data = json.loads((args.replay or DEFAULT).read_text())
        if data.get("revision") != REV or data.get("cases") != list(map(list, CASES)):
            parser.error("unexpected upstream revision or case schedule")
    display(data["samples"])
    if args.save:
        with args.save.open("x") as out:
            json.dump(data, out, indent=2)
            out.write("\n")
