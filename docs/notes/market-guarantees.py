#!/usr/bin/env python3
"""Offline measurement compatibility and settlement-prefix checks. No proof verification."""
import argparse
from dataclasses import dataclass, replace
from hashlib import sha256
import math
import re
import sys
from pathlib import Path

GGUF = '36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa'
PROMPT = (760, 6511, 314, 9338, 369)
PUBLIC_LOGS = {
    'disruption/build/registered.log': '0ce41de614680357a120d98aa6f9f18ab80927d27e22dbbcd022efb54854e05d',
    'launch/base/docs/notes/compute-log.md': 'd63913eb97129b114bc29f45156f4e28b863be4c9006676c486ee72dce7f6cea',
    'launch/compute-log-current.md': '531e84d72512bc9a517193cd156ea4dd8756983ea5932935bf64a743bf200318',
    'launch/terminal.log': '96c67d586100087845e278b030dee1b6a5d0ca1266a093e2a5ed3ec848262ab8',
}


@dataclass(frozen=True)
class Contract:
    step: str
    arithmetic: str
    temperature_q16: int
    worker_projections: int
    check: str
    payment: str
    selection: str = 'greedy-local'
    model: str = GGUF
    prompt: tuple = PROMPT
    chunk: int = 8
    act_bits: int = 10


LOCAL = Contract('decode-11751', 'ColMaxNorm7', 0, 0, 'local', 'none')
R1 = replace(LOCAL, worker_projections=96, check='private-R1-Everyday80',
             payment='D12-Everyday80-24x2')
ROUTES = {
    'local': LOCAL,
    'funded': R1,
    'tab': replace(R1, payment='DRGTAB01-1x100'),
    'replay': Contract('prefill', 'stapled-dyadic', 65536, 97,
                       'clear-registered-replay', 'fixture-token-2', 'sampled-VRF'),
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def admit(want):
    """Exact match to recorded contract metadata only, never an authorization."""
    for name, observed in ROUTES.items():
        if (observed == want and all(type(token) is int for token in want.prompt)
                and all(type(x) is type(vars(observed)[k]) for k, x in vars(want).items())):
            return name
    raise ValueError('no such measured combination of step, model, verification and payment')


def split(accepted, issued, durable, ack):
    """Latest available matured voucher wins. Assume no refund race."""
    require(all(type(v) is int for v in (accepted, issued, durable, ack)), 'integer counters')
    require(0 <= accepted <= 96, 'decode extent')
    require(0 <= ack <= durable <= issued <= accepted // 24, 'unearned or inconsistent tick')
    require(accepted <= (durable + 1) * 24, 'next group needs prior durable permit')
    require(accepted <= (ack + 1) * 24, 'synchronous buyer awaits prior ACK')
    earned = 2 * durable
    return earned, 130 + (10 - earned)


def report_prefix(accepted, issued, durable, ack):
    worker, buyer = split(accepted, issued, durable, ack)
    print(f'If closed now, worker {worker}, buyer {buyer} quote (reserve return {buyer-130}).')
    print(f'{accepted-24*durable} accepted projections beyond durable credit, '
          f'{durable-ack} durable ticks beyond ACK.')
    if issued > durable:
        print(f'If outbox redelivered before close, worker {2*issued}, buyer {140-2*issued} quote.')


def payloads():
    logical = 118784 + 2171424 + 4146432
    dpw = 2306079 + 4461473 + 2 * 194 * 16
    return {
        'replay response': 26050627,
        'funded crypto within DPW': logical,
        'funded DPW framed': dpw,
        'payment pipe incl setup/retry': 192 + 12 * (108 + 1),
        'claim package incl proof': 270697,
        'exit proof only': 263560,
    }


def bounds(size):
    # Local DirectP3Lab floor convention. Unknown byte composition.
    return 21000 + 10 * size, 21000 + 40 * size


def check_sources(root):
    records = []
    for path, expected in PUBLIC_LOGS.items():
        raw = (root / path).read_bytes()
        require(sha256(raw).hexdigest() == expected, path)
        records.append(' '.join(raw.decode().split()))
    cold, tab, full, exit_record = records
    sizes = payloads()
    require(f"proof response {sizes['replay response']} bytes" in cold
            and 'verified 1 paid ticks, repeated delivery advanced zero ticks' in cold,
            'cold replay')
    require(GGUF in tab and '12336 ms** vs **206 ms' in tab
            and '96 (9600 test units)' in tab, 'tab control')
    require(GGUF in full and '635 ms / 10.727 s' in full and '636 / 133 ms' in full
            and '11751 → 13' in full, 'matched decode')
    require('194 request-reply pairs | 2306079 / 4461473 B' in full
            and '118784 / 2171424 / 4146432 B' in full
            and '1296 / 12 B' in full and '192 B of initial buyer authority' in full,
            'DPW and private pipe')
    worker, buyer = split(96, 4, 4, 4)
    require(f"266138 / {sizes['claim package incl proof']} B" in full
            and f'Full continuation | 4 | {worker} / {buyer}' in full, 'claim')
    require(f"({sizes['exit proof only']} B)" in exit_record
            and f'withdrew {worker} quote, vault 250 -> {250-worker}' in exit_record
            and 'claim replay, withdrawal replay and redirect refused' in exit_record,
            'worker exit')


def checks():
    for name, row in ROUTES.items():
        require(admit(row) == name, name)
    bad = [
        dict(worker_projections=97), dict(temperature_q16=65536), dict(step='prefill'),
        dict(check='private-R1-Standard128'), dict(arithmetic='stapled-dyadic'),
        dict(payment='fixture-token-2'), dict(act_bits=8), dict(model='unregistered'),
        dict(prompt=PROMPT[:-1]), dict(prompt=tuple(map(float, PROMPT))),
        dict(chunk=1), dict(selection='sampled-VRF'), dict(temperature_q16=False),
    ]
    for mutation in bad:
        try:
            admit(replace(R1, **mutation))
        except ValueError:
            continue
        raise ValueError(f'accepted unsupported contract {mutation}')
    # Independent checks of all prefixes of the same successful service.
    for accepted in range(97):
        tick = accepted // 24
        require(split(accepted, tick, tick, tick) == (2*tick, 140-2*tick), 'prefix')
    for case, result in [
        ((24, 0, 0, 0), (0, 140)), ((48, 2, 1, 1), (2, 138)),
        ((48, 2, 2, 1), (4, 136)), ((53, 2, 2, 2), (4, 136)),
        ((96, 4, 4, 4), (8, 132)),
    ]:
        require(split(*case) == result, str(case))
    for case in [(23, 1, 1, 1), (25, 1, 0, 0), (25, 1, 1, 0), (48, 2, 1, 2),
                 (96, 5, 4, 4), (97, 4, 4, 4), (24, 0, 1, 0), (0, 0, 0, -1)]:
        try:
            split(*case)
        except ValueError:
            continue
        raise ValueError(f'accepted impossible counters {case}')
    require(bounds(26050627)[0] > 1 << 24 and bounds(6436640)[0] > 1 << 24,
            'calldata floor')
    require(tuple(payloads().values()) == (26050627, 6436640, 6773760, 1500, 270697, 263560),
            'transport accounting')


class Parser(argparse.ArgumentParser):
    def error(self, message):
        self.print_usage(sys.stderr)
        self.exit(3, f'invalid input: {message}\n')


def parse_constraint(key, value):
    require(key in vars(LOCAL) and value, f'bad constraint {key}={value}')
    if type(vars(LOCAL)[key]) is int:
        require(re.fullmatch(r'[0-9]+', value), f'nonnegative integer required for {key}')
        return int(value)
    if key == 'prompt':
        require(re.fullmatch(r'[0-9]+(?:,[0-9]+)*', value), 'expected comma-separated token IDs')
        return tuple(map(int, value.split(',')))
    if key == 'model':
        require(re.fullmatch(r'[0-9a-fA-F]{64}', value), 'expected GGUF SHA-256 hex')
        return value.lower()
    require(re.fullmatch(r'[A-Za-z0-9._-]+', value), f'bad identifier for {key}')
    return value


def main():
    p = Parser(description=__doc__, allow_abbrev=False,
               epilog='Exit 2 unmatched offer, 3 invalid input, 4 bad evidence, 5 failed self-check.')
    p.add_argument('--hbox', type=Path, help='optional archive root for public log digests')
    p.add_argument('--mbps', type=float, default=100, help='decimal aggregate serialization rate')
    p.add_argument('--prefix', type=int, nargs=4, metavar=('ACCEPTED', 'ISSUED', 'DURABLE', 'ACK'))
    p.add_argument('--require', dest='wanted', nargs='+', metavar='FIELD=VALUE',
                   help='exact buyer constraints, e.g. worker_projections=96 payment=fixture-token-2')
    args = p.parse_args()
    try:
        checks()
    except ValueError as err:
        p.exit(5, f'self-check failed: {err}\n')
    try:
        require(math.isfinite(args.mbps) and args.mbps > 0, 'positive finite Mbps required')
        if args.prefix:
            split(*args.prefix)
        wanted = {}
        for pair in args.wanted or ():
            key, _, value = pair.partition('=')
            require(key not in wanted, f'duplicate constraint {key}')
            wanted[key] = parse_constraint(key, value)
    except ValueError as err:
        p.error(str(err))
    if args.hbox:
        try:
            check_sources(args.hbox)
        except (ValueError, OSError) as err:
            p.exit(4, f'public evidence unavailable or inconsistent: {err}\n')
        print('4 public source snapshots and counters match')
    if wanted:
        candidates = {'funded': R1} if args.prefix else ROUTES
        matches = [row for row in candidates.values()
                   if all(vars(row)[key] == value for key, value in wanted.items())]
        if not matches:
            p.exit(2, 'refused: no measured contract satisfies buyer constraints\n')
    if args.prefix:
        report_prefix(*args.prefix)
    if wanted:
        for row in matches:
            print(admit(row), row)
        return
    print('hbox cold callback / restart+pay / ACK recovery s: 549.842 / 39.206 / 3.424')
    for label, remote, local in [('funded', 10727, 133), ('tab', 12336, 206)]:
        print(f'Persvati {label} decode {remote} ms vs local {local} ms ({remote/local:.2f}x)')
    print(f'Independent rows at {args.mbps:g} Mbps. Hypothetical floor gas, cap {1<<24}.')
    for item, n in payloads().items():
        low, high = bounds(n)
        print(f'{item:30} {n:9} B {8*n/1000/args.mbps:10.3f} ms {low:10}..{high:<10}',
              'impossible' if low > 1 << 24 else 'floor alone inconclusive')

    for target_ms in [10727, 133]:
        mbps = 8 * payloads()['funded DPW framed'] / 1000 / target_ms
        print(f'DPW serialization in {target_ms} ms needs about {mbps:.2f} Mbps')


if __name__ == '__main__':
    main()
