#!/usr/bin/env python3
"""Build/run the complete public DirectP3Lab native verifier from warm rlibs.

No Cargo, browser, EVM or private witness is used. The caller pins the plan,
rate and folding mode. Live root/nullifier/reserve policy is outside this test.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
LIBS = ('p3_binary_field', 'p3_binary_pcs', 'p3_challenger', 'p3_keccak',
        'p3_multilinear_util', 'p3_symmetric', 'p3_sumcheck', 'p3_whir',
        'postcard', 'serde_json')


def compile_runner(deps, output):
    deps = Path(deps).resolve(strict=True)
    externs = []
    for lib in LIBS:
        files = list(deps.glob(f'lib{lib}-*.rlib'))
        if len(files) != 1:
            raise ValueError(f'expected one warm {lib} rlib, found {len(files)}')
        externs += ['--extern', f'{lib}={files[0]}']
    subprocess.run(['rustc', '--edition=2024', '-O', '-C', 'target-cpu=native',
                    '-C', 'codegen-units=1', '-L', f'dependency={deps}',
                    *externs, HERE / 'p3_batch_child.rs', '-o', output],
                   check=True, env=dict(os.environ, RUSTUP_TOOLCHAIN='nightly',
                                        DSIG_THREADS='2', RAYON_NUM_THREADS='2'))
    return Path(output)


def run(exe, plan, rate, folded, packets, *, valid=True):
    p = subprocess.run([str(exe), str(plan), str(rate), str(int(folded)), *map(str, packets)],
                       text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       env=dict(os.environ, DSIG_THREADS='2', RAYON_NUM_THREADS='2'))
    if (p.returncode == 0) != valid:
        raise RuntimeError(f'expected valid={valid}, exit={p.returncode}\n{p.stdout}{p.stderr}')
    if not valid and (p.returncode != 1 or not p.stderr.startswith('Error: ')):
        raise RuntimeError(f'negative control crashed: {p.returncode} {p.stderr}')
    if valid:
        print(p.stdout, end='')
    return p


def negative_controls(exe, plan, rate, folded, packets, work, summaries):
    """Mutations cover every proof region and recombinations across packets."""
    originals = [{k: (p / f'{k}.bin').read_bytes() for k in ('program', 'public', 'proof')}
                 for p in packets]
    count = 0
    def refuse(data, label):
        nonlocal count
        path = work / f'negative-{count}-{label}'
        path.mkdir()
        for k, raw in data.items():
            (path / f'{k}.bin').write_bytes(raw)
        run(exe, plan, rate, folded, [path], valid=False)
        count += 1
    for data, summary in zip(originals, summaries, strict=True):
        proof = data['proof']
        for key, positions in [('program', [0]), ('public', [0, 64, 320, 351]),
                               ('proof', [0, 32, 1664, 1736, 2816, 2840, 4376, 4400, 4592,
                                          4624, 4648, 4840, 4872, 4896, 5088, 5856, 6095, len(proof)-1])]:
            for at in positions:
                changed = bytearray(data[key]); changed[at] ^= 1
                refuse(dict(data, **{key: bytes(changed)}), f'{key}-{at}')
        if folded:
            for at in (6096, 6119, 6120, 9719):
                changed = bytearray(proof); changed[at] ^= 1
                refuse(dict(data, proof=bytes(changed)), f'ring-{at}')
        counts = (43,31,22) if rate == 5 else (27,22,17)
        start = 6096 + (3624 if folded else 0)
        for n, width in zip(counts, (128,384,384), strict=True):
            for at in (start, start+n*width-1):
                changed = bytearray(proof); changed[at] ^= 1
                refuse(dict(data, proof=bytes(changed)), f'rows-{at}')
            changed = bytearray(proof)
            first, second = proof[start:start+width], proof[start+width:start+2*width]
            if first != second:
                changed[start:start+2*width] = second+first
                refuse(dict(data, proof=bytes(changed)), f'shuffled-rows-{start}')
            start += n*width
        for n in summary['sibling_counts']:
            for at in (start, start+32*n-1):
                changed = bytearray(proof); changed[at] ^= 1
                refuse(dict(data, proof=bytes(changed)), f'sibling-{at}')
            start += 32*n
        if start != len(proof):
            raise RuntimeError('unexpected sibling frontier shape')
        for malformed in (proof[:-1], proof+b'\0', proof+b'\0'*32, b'DWWP3N01'+proof):
            refuse(dict(data, proof=malformed), 'framing')
    for left, right in zip(originals, originals[1:]):
        for key in ('public', 'proof'):
            refuse(dict(left, **{key: right[key]}), f'recombined-{key}')
        # Keep most fields, substitute the other packet's memo word.
        memo = left['public'][:320] + right['public'][320:352]
        if memo != left['public']:
            refuse(dict(left, public=memo), 'recombined-memo')
    # A packet list has no implicit order; intact packets remain valid shuffled.
    run(exe, plan, rate, folded, list(reversed(packets)))
    print(json.dumps({'negative_controls': count, 'shuffled_intact_packets': 'accepted',
                      'live_vault_checked': False}))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('packets', nargs='+', type=Path)
    ap.add_argument('--plan', required=True, type=Path)
    ap.add_argument('--rate', required=True, type=int, choices=(5,8))
    ap.add_argument('--unfolded', action='store_true')
    driver = ap.add_mutually_exclusive_group(required=True)
    driver.add_argument('--deps', type=Path)
    driver.add_argument('--exe', type=Path)
    ap.add_argument('--out', type=Path, help='retain compiled executable')
    ap.add_argument('--negative', action='store_true', help='run mutation and recombination controls')
    args = ap.parse_args()
    if args.out and not args.deps:
        ap.error('--out requires --deps')
    with TemporaryDirectory(prefix='p3-batch-child-') as tmp:
        work = Path(tmp)
        exe = compile_runner(args.deps, args.out.resolve() if args.out else work/'child') if args.deps else args.exe.resolve(strict=True)
        result = run(exe, args.plan.resolve(strict=True), args.rate, not args.unfolded, args.packets)
        if args.negative:
            summaries = [json.loads(line)['report'] for line in result.stdout.splitlines()]
            negative_controls(exe, args.plan.resolve(strict=True), args.rate, not args.unfolded, args.packets, work, summaries)


if __name__ == '__main__':
    main()
