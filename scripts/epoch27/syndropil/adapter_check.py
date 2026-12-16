"""Pair provider and verifier fixtures from trajectory_replay on a PUBLIC test seed.

This measures the private reranker proof. Reconstruct the verifier file from
the fixed prompt and 64 returned IDs independently, as in adapter-proof.md.
Neither a provider feature file nor this example's seed is a trust anchor.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory
from time import perf_counter

T = 64
N = 128
ROW = 644


def signs(seed):
    return bytes(sha256(f"syndropil-v{seed}-{i}".encode()).digest()[0] & 1 for i in range(N))


def ids(fixture):
    if len(fixture) != T*ROW:
        raise ValueError('expected exactly 64 feature rows')
    return b''.join(fixture[i-4:i] for i in range(ROW, len(fixture)+1, ROW))


def controls(args, temp):
    producer = args.producer.read_bytes()
    verifier = args.verifier.read_bytes()
    if args.producer.samefile(args.verifier) or producer != verifier:
        raise ValueError('provide separate, matching generation and public replay files')
    chosen = ids(verifier)
    seed = signs(args.seed)
    release = seed + os.urandom(16)
    env = dict(os.environ, DSIG_THREADS='2', RAYON_NUM_THREADS='2')
    binary = [str(args.binary), '--bonsai-equilibrium']
    nonce = temp/'nonce'
    nonce.write_bytes(os.urandom(32))
    pin = subprocess.check_output(binary+['register'], input=release, env=env).decode().strip()
    rows = {}
    tests = []

    def call(mode, width, receipt, features, key=pin, job=nonce, reject=None):
        start = perf_counter()
        proc = subprocess.run(binary+[mode,str(width),str(features),str(job),key,str(receipt)],
                              env=env, input=release if mode=='issue' else b'',
                              capture_output=True)
        wall = perf_counter() - start
        if reject:
            if proc.returncode != 1 or not proc.stderr.startswith(b'rejected:'):
                raise ValueError((reject, proc.returncode, proc.stdout, proc.stderr))
            tests.append(reject)
            return
        proc.check_returncode()
        d = dict(part.split('=') for part in proc.stdout.decode().split())
        return dict(rows_per_group=int(d['rows_per_group']), bytes=int(d['bytes']),
                    graph_s=float(d['graph_s']), work_s=float(d['work_s']), wall_s=round(wall,6))

    for trial in range(args.reps):
        for w in ((64,8,1) if trial%2==0 else (1,8,64)):
            proof = temp/f'{w}_{trial}'
            issued = call('issue',w,proof,args.producer)
            checked = call('verify',w,proof,args.verifier)
            if issued['bytes'] != proof.stat().st_size or checked['bytes']!=issued['bytes']:
                raise ValueError('receipt size mismatch')
            rows.setdefault(w,[]).append(dict(issue=issued,verify=checked))

    proof = temp/'64_0'
    changed = temp/'altered'
    changed.write_bytes(os.urandom(32))
    call('verify',64,proof,args.verifier,job=changed,reject='different job')
    call('verify',64,proof,args.verifier,key=sha256(pin.encode()).hexdigest(),reject='different pin')
    changed.write_bytes(proof.read_bytes()[:-1])
    call('verify',64,changed,args.verifier,reject='truncated')
    changed.write_bytes(proof.read_bytes()+b'x')
    call('verify',64,changed,args.verifier,reject='extra bytes')
    # A last decision edit cannot change the causal input of any row.
    # Replace it with a different, still valid, shortlist member.
    sub = verifier[-ROW+N:-4]
    alt = sub[:4] if sub[:4] != chosen[-4:] else sub[4:8]
    changed.write_bytes(verifier[:-4]+alt)
    call('verify',64,proof,changed,reject='wrong final choice')
    call('issue',64,temp/'wrong-choice',changed,reject='wrong choice at issuance')
    changed.write_bytes(verifier[ROW:2*ROW]+verifier[:ROW]+verifier[2*ROW:])
    call('verify',64,proof,changed,reject='reordered features')
    changed.write_bytes(bytes([verifier[0]^1])+verifier[1:])
    call('verify',64,proof,changed,reject='feature byte')
    multi = (temp/'8_0').read_bytes()
    k = int.from_bytes(multi[:4],'little')+4
    bound = k+int.from_bytes(multi[k:k+4],'little')+4
    changed.write_bytes(multi[k:bound]+multi[:k]+multi[bound:])
    call('verify',8,changed,args.verifier,reject='crossed receipts')
    changed.write_bytes(multi[:k]+multi[bound:])
    call('verify',8,changed,args.verifier,reject='missing receipt')
    stats = {w:{mode:{k:median(x[mode][k] for x in runs) for k in runs[0][mode]}
                for mode in ('issue','verify')} for w,runs in rows.items()}
    return dict(seed=args.seed, output_ids=[int.from_bytes(chosen[i:i+4],'little')
                                          for i in range(0,len(chosen),4)],
                public_features_sha256=sha256(verifier).hexdigest(), rejected=tests,
                median=stats, runs=rows)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('producer', type=Path)
    p.add_argument('verifier', type=Path)
    p.add_argument('--seed',type=int, default=2)
    p.add_argument('--reps', type=int, default=3)
    p.add_argument('--binary', type=Path, default=Path('target/release/examples/sealed_decision'))
    a = p.parse_args()
    if a.reps<1:
        p.error('at least one trial required')
    with TemporaryDirectory() as d:
        print(json.dumps(controls(a,Path(d)),indent=2))


if __name__ == '__main__':
    main()
