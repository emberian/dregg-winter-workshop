#!/usr/bin/env python3
"""Run a local purchase, check the two recovery cuts and emit aggregate costs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import signal
import time

ROOT = Path(__file__).resolve().parents[1]
DEFAULT = Path(os.environ.get('CARGO_TARGET_DIR', ROOT / 'target')) / 'debug/examples/service_network'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def rows(log, pattern, count):
    found = re.findall(pattern, log, re.MULTILINE)
    require(len(found) == count, f"expected {count} records for {pattern}, saw {len(found)}")
    return found


def seconds(value):
    number, unit = re.fullmatch(r'([0-9]+(?:\.[0-9]+)?)(s|ms|µs|us|ns)', value).groups()
    return float(number) * {'s': 1, 'ms': .001, 'µs': 1e-6, 'us': 1e-6, 'ns': 1e-9}[unit]


def reconcile(log, tier):
    funding, = rows(log, rf'^Pool5 {tier}: recovered (\d+) quote; reserved (\d+) \+ (\d+), change (\d+), funding proof (\d+) B$', 1)
    quote, left, right, change, proof = map(int, funding)
    require(quote == left + right + change == 140 and left == right == 10, 'funding mismatch')
    proofs = rows(log, r'^proof response (\d+) B in (\S+), verified and paid in (\S+)$', 4)
    workers = rows(log, r'^worker (\d+) generation step (\d+) → token \d+, lease tick (\d+)$', 4)
    require([(int(step), int(tick)) for _, step, tick in workers] == [(1,1),(2,2),(3,1),(4,2)],
            'worker inherited a charge or skipped work')
    require(len({pid for pid, _, _ in workers}) >= 3, 'missing worker replacement')
    total = sum(int(n) for n, _, _ in proofs)
    prefix = sum(int(n) for n, _, _ in proofs[:2])
    checks = rows(log, r'^fresh audit: (\d+) response bytes, (\d+) pins bytes, (\d+) tokens, (\d+) paid, ticks \[(\d+), (\d+)\], (\d+) refunded$', 2)
    for row, expected, b in zip(checks, (prefix, total), (0,2)):
        payload, pins, tokens, paid, first, second, refund = map(int, row)
        require(pins > 0 and payload == expected, 'audit bytes differ from verified responses')
        require(first == 2 and second == b and tokens == first + second and paid == 2 * tokens
                and paid + refund == left + right, 'audit does not reconcile')
    restored = rows(log, r'^controller (\d+) restored (\d+) receipts from (\d+) B in (\S+), proof file checked in (\S+)$', 2)
    require(restored[0][0] != restored[1][0], 'same controller process at both cuts')
    cuts = []
    for n, (_, count, size, replay, scan) in enumerate(restored, start=2):
        require(int(count) == n and int(size) > 0, 'unexpected controller receipt count')
        cuts.append(dict(receipts=n, checkpoint_bytes=int(size), replay_s=seconds(replay),
                         proof_scan_s=seconds(scan), retained_response_bytes=sum(int(x[0]) for x in proofs[:n])))
    rows(log, r'^ordinary fulfill refused competing donor result after transfer, payment stayed at tick 2$', 1)
    rows(log, r'^superseded idle evidence rejected after first successor payment$', 1)
    rows(log, r'^identical published callback recovered the same first payment$', 1)
    rows(log, r'^Recovered after preparation, donor retirement and successor link\. Private record 244 B, donor tick 2, successor tick 0$', 1)
    rows(log, r'^source offline, 180 B continuation, successor bill zero$', 1)
    rows(log, r'^pre-transfer controller recovered the identical published grant$', 1)
    rows(log, r'^recovered first successor reply before payment$', 1)
    rows(log, r'^Fresh portal after expiry confirmed the linked successor at tick 1 without resuming service$', 1)
    exits = rows(log, r'^Worker (\d+) withdrew (\d+) quote, vault (\d+), replay refused, proof (\d+) B$', 2)
    require([(int(i),int(a),int(v)) for i,a,v,_ in exits] == [(1,4,246),(2,4,242)], 'withdrawals differ')
    balances, = rows(log, r'^Reopened balances: workers \[(\d+), (\d+)\], buyer (\d+), seller (\d+); buyer with B idle (\d+), both idle (\d+)\.$', 1)
    a,b,buyer,seller,idle,both = map(int,balances)
    require(quote == a+b+buyer == a+idle == both and a == b == 4 and buyer+seller == 242,
            'reopened balances do not reconcile')
    return dict(auction=tier, funding_proof_bytes=proof, worker_response_bytes=total,
                avoided_prefix_rewrite_bytes=prefix, exit_proof_bytes=sum(int(r[3]) for r in exits),
                prove_s=sum(seconds(r[1]) for r in proofs), verify_and_pay_s=sum(seconds(r[2]) for r in proofs),
                cuts=cuts, buyer=buyer, buyer_idle=idle, worker_payments=[a,b])


def capture(exe, env, timeout):
    # The controller creates worker and audit subprocesses. They belong to
    # this local run even if the controller exits while a pipe is open.
    with subprocess.Popen([str(exe), '--synthetic'], env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding='utf8', start_new_session=True) as process:
        try:
            text, _ = process.communicate(timeout=timeout)
            if process.returncode:
                raise subprocess.CalledProcessError(process.returncode, process.args)
            return text
        except BaseException:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.wait()
            raise


def run(exe, tier):
    exe = exe.resolve(strict=True)
    env = dict(os.environ, DSIG_THREADS='2', RAYON_NUM_THREADS='2', DREGG_AUCTION_TIER=tier)
    for key in ['DREGG_BONSAI_2B_GGUF','DREGG_COMPARE_EXITS','DREGG_INFERENCE_STATUS']:
        env.pop(key,None)
    start = time.monotonic()
    transcript = capture(exe, env, timeout=600)
    elapsed = time.monotonic()-start
    report = reconcile(transcript, tier)
    for before,after in [('ticks [2, 0]', 'ticks [1, 1]'), ('lease tick 1','lease tick 2'),
                         ('buyer 132','buyer 131'), ('fresh audit:', 'absent:'),
                         ('recovered first successor reply before payment', '')]:
        require(before in transcript,'missing mutation control')
        try:
            reconcile(transcript.replace(before,after,1),tier)
        except ValueError:
            continue
        raise ValueError('inconsistent transcript accepted')
    report.update(elapsed_s=elapsed, transcript_sha256=hashlib.sha256(transcript.encode()).hexdigest())
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--exe',type=Path,default=DEFAULT)
    parser.add_argument('--tier',choices=('Everyday80','Standard128'),default='Everyday80')
    args=parser.parse_args()
    print(json.dumps(run(args.exe,args.tier),indent=2))
