"""End-to-end local test. Public benchmark signs, trusted engine, no network."""
import argparse
import json
import subprocess
from hashlib import file_digest, sha256
from pathlib import Path
from secrets import token_bytes
from tempfile import TemporaryDirectory
from time import perf_counter

from adapter_check import ids, signs
import prefix_receipt as pr


def replay(cmd, seed, base, depth, cap):
    # The harness freezes a local pin before generation. A real client
    # would use a separately authenticated directory of provider pins.
    bits = signs(seed)
    pin, packet, blinds = pr.enroll(bits)
    registered = pr.register(pin, packet)
    if registered is None:
        raise ValueError("registration rejected")
    job = token_bytes(32)
    record = dict(seed=seed, depth=depth, cap=cap, enrollment_B=len(packet), pin=pin.hex())
    with TemporaryDirectory(dir=base) as tmp:
        provider = Path(tmp)/"provider"
        buyer = Path(tmp)/"buyer"
        t0 = perf_counter()
        result = subprocess.run([*cmd,"--produce",provider], input=bits)
        if result.returncode:
            return dict(record, status="generator stopped", code=result.returncode)
        t1 = perf_counter()
        raw = provider.read_bytes()
        answer = ids(raw)
        public = pr.features(raw)
        proof = pr.prove(registered,job,public,bits,blinds,depth=depth,cap=cap)
        t2 = perf_counter()
        # No provider features, reranker bits or blind scalars go into
        # this separate invocation. Only the 64 selected IDs are supplied.
        subprocess.run([*cmd,"--features",buyer],input=answer,check=True)
        t3 = perf_counter()
        replayed = buyer.read_bytes()
        if ids(replayed) != answer:
            raise ValueError("wrong answer in replay")
        reconstructed = pr.features(replayed)
        passed = pr.verify(registered,job,reconstructed,proof,depth=depth,cap=cap)
        t4 = perf_counter()
        if raw != replayed or passed != (proof is not None):
            raise ValueError("generation, public replay or receipt disagreed")
        if seed in (1,2):
            assert sha256(raw).hexdigest() == pr.obs.PINS[seed-1]
            assert passed
        record.update(status="verified" if passed else "no receipt",
                      answer_B=len(answer), proof_B=len(proof or b""),
                      features_sha256=sha256(replayed).hexdigest(),
                      seconds=dict(generate=t1-t0,issue=t2-t1,replay=t3-t2,verify=t4-t3))
        if depth and cap:
            # Diagnostic only. Keep the service policy fixed, including on
            # abstention. The blind-free measurements are for public fixtures.
            for label, depth0, cap0 in [("initial",0,0),("unlimited",depth,0)]:
                diag = pr.prove(registered,job,public,bits,blinds,depth=depth0,cap=cap0)
                assert pr.verify(registered,job,reconstructed,diag,depth=depth0,cap=cap0) == (diag is not None)
                record[label+"_B"] = len(diag or b"")
        if passed:
            # A fresh, valid enrollment can make a new claim only under
            # its own pin. A retry cannot change the original registration.
            alt = bytearray(bits)
            alt[-1] ^= 1
            pin2, packet2, blinds2 = pr.enroll(alt)
            points2 = pr.register(pin2,packet2)
            proof2 = pr.prove(points2,job,public,alt,blinds2,depth=depth,cap=cap)
            assert proof2 and pr.verify(points2,job,reconstructed,proof2,depth=depth,cap=cap)
            assert pr.register(pin,packet2) is None
            assert not pr.verify(registered,job,reconstructed,proof2,depth=depth,cap=cap)
            assert not pr.verify(points2,job,reconstructed,proof,depth=depth,cap=cap)
            assert not pr.verify(registered,token_bytes(32),reconstructed,proof,depth=depth,cap=cap)
            assert not pr.verify(registered,job,reconstructed,proof,depth=(depth+1)%3,cap=cap)
            record["changed_release_and_job_rejected"] = True
        return record


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("requires enabled assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("engine",type=Path)
    parser.add_argument("model",type=Path)
    parser.add_argument("seeds",type=int,nargs="+")
    parser.add_argument("--depth",type=int,choices=(0,1,2),default=0)
    parser.add_argument("--cap",type=int,choices=(0,2),default=0)
    args = parser.parse_args()
    with args.model.open("rb") as f:
        if file_digest(f,"sha256").digest() != pr.MODEL:
            raise ValueError("unrecognized model")
    for seed in args.seeds:
        print(json.dumps(replay([args.engine.resolve(),args.model.resolve(),"64"], seed, Path.cwd(), args.depth, args.cap)),
              flush=True)
