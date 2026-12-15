"""Run Agave 4.5.0 on hash-pinned solana-thin data (Apache-2.0), no validator required."""
import hashlib
import io
import json
from pathlib import Path
import struct
import subprocess
import sys
import tarfile
import urllib.request

ROOT = Path(__file__).resolve().parent
URL = "https://static.crates.io/crates/solana-thin/solana-thin-0.2.0.crate"
SHA256 = "ec0a0543c5831ef145450270103c6424ced2b49ac1343c64bf642384fa8da92d"


def table(rows):
    data = struct.pack("<I", len(rows))
    for row in rows:
        data += bytes.fromhex(row["bls_pubkey"]) + struct.pack("<Q", row["stake"])
    return data.hex()


def cases(archive):
    def fixture(name):
        f = archive.extractfile(f"solana-thin-0.2.0/tests/vectors/{name}.json")
        return json.load(f)

    oracle = fixture("agave-v4.4.1")
    yield dict(epoch=1064, validator_set=table(oracle["validators"]),
               shred_version=oracle["shred_version"], certificates=oracle["certificates"])

    # Extract only the certificate prefix of this third-party STP1 proof.
    doc = fixture("mainnet-block-473100911")
    proof = bytes.fromhex(doc["proof_of_first_transaction"])
    prefix = struct.Struct("<4sBQ32s96sH")
    magic, kind, slot, block, sig, size = prefix.unpack_from(proof)
    if (magic, kind, slot, block.hex()) != (b"STP\x01", 0, doc["slot"], doc["block_id"]):
        raise ValueError("unexpected proof prefix")
    doc["certificates"] = [dict(slot=slot, block_id=block.hex(), signature=sig.hex(),
                                bitmap=proof[prefix.size:prefix.size + size].hex())]
    yield doc

    # Only the vote accounts and BLS keys come from the mid-epoch account query. Weights are
    # from the frozen snapshot. The Rust side checks the resulting table hash.
    doc = fixture("mainnet-certificates-1096")
    rows = fixture("mainnet-vote-accounts")["accounts"]
    for row in rows:
        row["stake"] = doc["stake_in_epoch_stakes"][row["vote_pubkey"]]
    rows.sort(key=lambda row: (-row["stake"], row["bls_pubkey"]))
    doc["validator_set"] = table(rows)
    yield doc
    yield fixture("mainnet-certificates-1097")


def verify_footer(archive, block):
    # Take the block ID from the native verifier. Rebuild the compact witness
    # from the upstream shreds before checking the footer against that ID.
    sys.path.insert(0, str(ROOT.parent / "bank"))
    from footer import compact, extract

    source = archive.extractfile("solana-thin-0.2.0/tests/vectors/mainnet-block-473100911.json")
    witness = compact(json.load(source))
    bank, tick, parent = extract(block["slot"], block["shred_version"],
                                 bytes.fromhex(block["block_id"]), witness)
    print(f'footer slot={block["slot"]} bank_hash={bank.hex()} tick={tick.hex()} parent={parent[0]}')


if __name__ == "__main__":
    data = (Path(sys.argv[1]).read_bytes() if len(sys.argv) == 2
            else urllib.request.urlopen(URL, timeout=30).read())
    if hashlib.sha256(data).hexdigest() != SHA256:
        raise SystemExit("wrong fixture archive")
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as archive:
        inputs = [{k: doc[k] for k in ("epoch", "shred_version", "validator_set", "certificates")}
                  for doc in cases(archive)]
        run = subprocess.run(["cargo", "run", "--quiet", "--locked", "-j", "2"],
                             cwd=ROOT, input=json.dumps(inputs).encode(),
                             stdout=subprocess.PIPE, check=True)
        blocks = [json.loads(line) for line in run.stdout.splitlines()]
        print(run.stdout.decode(), end="")
        [certified] = [b for b in blocks if b["slot"] == 473100911]
        verify_footer(archive, certified)
