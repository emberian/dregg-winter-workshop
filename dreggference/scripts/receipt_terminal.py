# /// script
# requires-python = ">=3.10"
# dependencies = ["pycryptodome>=3.19"]
# ///
"""Cold native decision for the fixed four-account test graph, with a local checkpoint."""

import argparse
import hashlib
import re
import json
import os
from pathlib import Path
import sqlite3
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

from receipt_policy import CHUNK, check, diamond, digest, framing, manifest, statement

# Independently computed from the four public requests and registered keys.
EXPECTED = bytes.fromhex("4a69b3ff696c09551a2a3267b02a9a915cefa2dc64c13502ca384129afcf4bf8")


def verify(binary, raw, profile):
    """Check one immutable snapshot against receiver-owned requests in a fresh process."""
    approval, outputs = diamond()
    framing(raw, profile == "SDG2")
    check(raw[8:232] == b"".join(outputs[:-1]), "unexpected intermediate frontier")
    claim = statement(approval, raw[8:232])
    check(digest(claim) == EXPECTED, "unregistered graph statement")
    flags = ["--packed"] if profile == "SDG2" else []
    with TemporaryDirectory(prefix="receipt-terminal-") as tmp:
        root = Path(tmp)
        (root / "approval").write_bytes(approval)
        (root / "proof").write_bytes(raw)
        started = perf_counter()
        result = subprocess.run(
            [binary, *flags, "verify", "approval", "proof"],
            cwd=root,
            env=dict(os.environ, DSIG_THREADS="2", RAYON_NUM_THREADS="1"),
            capture_output=True,
            text=True,
            timeout=60,
        )
        elapsed = perf_counter() - started
    check(result.returncode == 0, "native verification failed")
    lines = result.stdout.splitlines()
    check(len(lines) == 2 and re.fullmatch(
        rf"cold decision bytes={len(raw)} time=[0-9]+(?:[.][0-9]+)?(?:ns|µs|ms|s)", lines[0]
    ) and lines[1] == "order, key, expected tip, intermediate, length and cycle controls passed",
          "missing native decision or controls")
    return claim, approval[-32:], round(1000 * elapsed, 2)


def record(database, claim, tip, profile, proof_id):
    # The graph statement already binds the requested initial states, relation
    # keys, call counts, ordered intermediate results and requested final tip.
    # Protocol and proof identity are evidence metadata, never the consumption key.
    db = sqlite3.connect(database, timeout=10)
    try:
        with db:
            db.execute("BEGIN IMMEDIATE")
            db.execute(
                """CREATE TABLE IF NOT EXISTS checkpoints(
                   claim BLOB PRIMARY KEY, tip BLOB NOT NULL,
                   profile TEXT NOT NULL, manifest BLOB NOT NULL)"""
            )
            cursor = db.execute(
                """INSERT INTO checkpoints VALUES(?,?,?,?)
                   ON CONFLICT(claim) DO NOTHING""",
                (claim, tip, profile, proof_id),
            )
            saved_tip, saved_profile, saved_id = db.execute(
                "SELECT tip,profile,manifest FROM checkpoints WHERE claim=?", (claim,)
            ).fetchone()
            check(saved_tip == tip, "local checkpoint disagrees with approved tip")
            return {
                "inserted": cursor.rowcount == 1,
                "storedProfile": saved_profile,
                "storedManifest": saved_id.hex(),
            }
    finally:
        db.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verifier", type=Path, required=True, help="trusted recursive_dag binary")
    parser.add_argument("--profile", choices=("SDG1", "SDG2"), required=True)
    parser.add_argument("--proof", type=Path, required=True)
    parser.add_argument("--db", type=Path, required=True, help="receiver's local SQLite checkpoint file")
    args = parser.parse_args()
    with args.proof.open("rb") as f:
        raw = f.read(8 * CHUNK + 1)
    try:
        verifier = args.verifier.resolve(strict=True)
        with verifier.open("rb") as binary:
            binary_id = hashlib.sha256(binary.read()).hexdigest()
        proof_id = manifest(raw)
        claim, tip, elapsed = verify(verifier, raw, args.profile)
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        parser.error(str(error))
    checkpoint = record(args.db, claim, tip, args.profile, proof_id)
    print(json.dumps({
        "nativeVerified": True,
        "verifierSha256": binary_id,
        "evmAuthorized": False,
        "profile": args.profile,
        "proofBytes": len(raw),
        "manifest": proof_id.hex(),
        "statementBytes": len(claim),
        "statementKeccak": digest(claim).hex(),
        "expectedTip": tip.hex(),
        "processMs": elapsed,
        **checkpoint,
    }))


if __name__ == "__main__":
    main()
