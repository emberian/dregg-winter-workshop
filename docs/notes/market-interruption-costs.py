#!/usr/bin/env python3
"""Offline interruption budgets for archived local runs. No proofs, RPC or wallet."""
import argparse
import copy
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
CAP = 1 << 24
# Content identities bind ordered control and shared rows, even if a
# permutation keeps all gas totals identical.
ARCHIVE = '2b323c3a7933f9f0a1cea3eb781dfe95f2b2523252733e4895318e5f25e0c575'
LOGS = {
    'next/converged-Everyday80.log': '529d2374f4b13947c0dad284c895d0e38dc8aee7a73f1f4c52e2f23faeda50ed',
    'next/converged-Standard128.log': '70dcd45b4a17acad212269ff28b27cfc37a1f067d7ec701fd96bf4a372c211b3',
    'cold/2b.log': 'a0ef6900b072bfb0f3e7d3376d9142ba2158112a00d5677f13c07b34d6900362',
}


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def receipt(row):
    size, zeros = row['bytes'], row['zeros']
    floor = 21000 + 40 * size - 30 * zeros
    require(0 <= zeros <= size and row['floor'] == floor <= row['gas'] <= CAP, 'wire floor or cap')
    return row['gas']


def threshold(deltas, overhead):
    """Fewest completions that cover overhead for every subset of this size."""
    ordered = sorted(deltas)
    for k in range(1, len(ordered)+1):
        if sum(ordered[:k]) >= overhead:
            return k, sum(ordered[:k]) - overhead
    raise ValueError('no break-even subset')


def phase(p, n, rate, exiting):
    require(p['exit'] is exiting and p['scope'] == 'DirectP3Lab' and p['rate'] == rate, 'phase scope')
    require(len(p['roots']) == n//8 and all(len(p[k]) == n for k in
            ('spends','control','walletMs','proofBytes')), 'width')
    shared = [receipt(row) for row in p['spends']]
    direct = p['control']
    certificate = receipt(p['batch'])
    require(p['batch']['bytes'] == {8:16672, 16:30336}[n], 'certificate width')
    require(all(0 < x <= CAP for x in direct), 'control cap')
    require(0 < p['publication'] == p['ordinaryPublication'] <= CAP, 'unequal publication')
    require(sum(shared)+certificate+p['publication'] == p['total'], 'shared total')
    require(sum(direct)+p['ordinaryPublication'] == p['controlTotal'], 'control total')
    stale = p['staleGas']
    require(stale == p['spends'][0]['floor'], 'row zero stale control')
    delta = [d-s for d,s in zip(direct,shared,strict=True)]
    require(min(delta) > 0 and sum(delta)-certificate == p['controlTotal']-p['total'], 'paired savings')
    # Row zero already paid directly. Its refused shared submission adds
    # gas but contributes no shared completion. Other rows stay in order.
    normal = threshold(delta, certificate)
    raced = threshold(delta[1:], certificate+stale)
    check_threshold(delta, certificate, normal)
    check_threshold(delta[1:], certificate+stale, raced)
    loss = delta[0]+stale
    return normal, raced, min(delta), loss, n*8_000_000-p['total'], sum(delta)-certificate-loss


def analyze(data):
    require(data['scope'] == 'DirectP3Lab with shared wiring, including publication'
            and data['chain'] == 'Local Osaka Anvil, 31337', 'wrong archive')
    rows = {}
    for run in data['runs']:
        result = run['result']
        n, rate = result['width'], result['rate']
        require(result['batchSettled'] and result['emptyReserves']
                and result['allPaidWei'] == n*200, 'incomplete settlement')
        phases = run['phases']
        for key, total in [('total','throughExit'), ('controlTotal','controlThroughExit')]:
            require(sum(p[key] for p in phases) == result[total], 'mixed payment history')
        for p, exiting in zip(phases, (False,True), strict=True):
            key = n,rate,'exit' if exiting else 'transfer'
            require(key not in rows, 'duplicate phase')
            rows[key] = phase(p,n,rate,exiting)
    require({k[:2] for k in rows} == {(8,5),(8,8),(16,8)}, 'missing profile')
    return rows


def rejected(fn, reason):
    try:
        fn()
    except ValueError as exc:
        require(str(exc) == reason, f'unexpected refusal {exc}')
    else:
        raise ValueError('accepted mutation '+reason)


def check_threshold(values, cost, result):
    # Independently check the two boundary sizes. Even the most
    # favorable k-1 rows fall short in these six captures.
    k, margin = result
    below = max(map(sum, combinations(values, k-1)))
    above = min(map(sum, combinations(values, k)))
    require(below < cost <= above and above-cost == margin, 'subset boundary')


def controls(data):
    for field, value, reason in [
        ('rate',5,'phase scope'), ('publication',0,'unequal publication'),
        ('staleGas',0,'row zero stale control'), ('control',[],'width'),
        ('exit',True,'phase scope')]:
        bad = copy.deepcopy(data)
        bad['runs'][2]['phases'][0][field] = value
        rejected(lambda: analyze(bad),reason)
    bad = copy.deepcopy(data)
    bad['runs'][2]['phases'][0]['spends'][0]['zeros'] += 1
    rejected(lambda: analyze(bad),'wire floor or cap')
    require(threshold([10,2,3],5) == (2,0), 'subset ordering or strict comparison')
    rejected(lambda: threshold([2,3],6),'no break-even subset')


def service(text, profile):
    require(f'Pool5 {profile}: recovered 140 quote; reserved 10 + 10, change 120' in text, 'funding')
    require('source offline, 180 B continuation, successor bill zero' in text, 'handoff')
    require('superseded idle evidence rejected' in text and 'reconciled lost replies' in text, 'recovery')
    cuts = re.findall(r'fresh audit: (\d+) response bytes, (\d+) pins bytes, (\d+) tokens, (\d+) paid, ticks \[(\d+), (\d+)\], (\d+) refunded', text)
    require(len(cuts) == 2, 'audit cuts')
    for cut,b in zip(cuts,[0,2]):
        payload,pins,tokens,paid,a,tick,refund = map(int,cut)
        require(a == 2 and tick == b and tokens == a+tick and paid == 2*tokens
                and paid+refund == 20, 'lease conservation')
    require('workers [4, 4], buyer 132, seller 110; buyer with B idle 136, both idle 140.' in text, 'balances')
    return tuple((int(c[0]),int(c[1])) for c in cuts)


def cold(text):
    require('cold_registered_2b ... ok' in text and 'proof response 26050627 bytes' in text, 'cold response')
    require(re.findall(r'controller (\d+) bytes',text) == ['1618','1740','1740','1623'], 'checkpoint')
    phases = re.findall(r'cold phase (\d+) completed in ([\d.]+)s',text)
    require([i for i,t in phases] == ['0','1','2'], 'cold cuts')
    seconds = tuple(Decimal(t) for i,t in phases)
    require(min(seconds)>0, 'time')
    return seconds


def audit_row(profile, a, b):
    pairs = (a, b, (b[0]-a[0], b[1]-a[1]))
    return '| '+profile+' | '+' | '.join(f'{size:,} / {pins:,}' for size,pins in pairs)+' |'


def check_note(note, rows):
    for key, (clean, raced, minimum, loss, room, saving) in rows.items():
        values = (*key, *clean, *raced, room)
        cells = [f'{v:,}'.replace('-', '−') if isinstance(v,int) else v for v in values]
        require(note.count('| '+' | '.join(cells)+' |') == 1, 'phase table')
        if key[0] == 16:
            require(0 < room < minimum and saving > 0, 'phase target')
    profiles = set()
    for line in note.splitlines():
        if not line.startswith(('| Everyday80 |', '| Standard128 |')):
            continue
        profile = line.split('|')[1].strip()
        require(profile not in profiles, 'duplicate funding profile')
        profiles.add(profile)
        a, b, delta = [tuple(int(x.strip().replace(',', '')) for x in cell.split('/'))
                       for cell in line.split('|')[2:-1]]
        require(audit_row(profile,a,b) == line, 'evidence growth')
    require(profiles == {'Everyday80','Standard128'}, 'funding profiles')


def hbox(root, note):
    for name, digest in LOGS.items():
        raw = (root/name).read_bytes()
        require(sha256(raw).hexdigest() == digest, 'different hbox log '+name)
        text = raw.decode()
        if name.startswith('cold/'):
            first,second,third = cold(text)
            for interval in (first,second,third,second+third):
                require(f'{interval:.2f} seconds' in note, 'registered timing')
            rejected(lambda: cold(text.replace('1740','1623',1)),'checkpoint')
            print(f'2B pre-voucher {first}s, recheck and accept {second}s, reconcile {third}s, remaining {second+third}s')
        else:
            profile = Path(name).stem.split('-')[1]
            a,b = service(text,profile)
            require(audit_row(profile,a,b) in note, 'audit evidence')
            rejected(lambda: service(text.replace('16 refunded','15 refunded'),profile),'lease conservation')
            print(f'{profile} response/pins B {a} -> {b}, difference {b[0]-a[0]}/{b[1]-a[1]}, extra paid 4 quote')


def race_budget(phase, chance, race_on_fallback, delay_price):
    """For row zero only. Direct execution is the outside option."""
    delta = phase['control'][0] - phase['spends'][0]['gas']
    penalty = race_on_fallback * phase['staleGas']
    advantage = chance * delta - (1-chance) * penalty
    hurdle = penalty / (delta+penalty)
    return hurdle, max(0, advantage) / delay_price


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive',type=Path,default=HERE/'p3-joint.json')
    parser.add_argument('--hbox',type=Path,help='original run directory for the separate funded and cold checks')
    parser.add_argument('--chance',type=Fraction,default=Fraction(1,2),help='scenario chance of timely shared execution')
    parser.add_argument('--delay-price',type=int,default=100000,help='scenario gas equivalent per second of delay')
    parser.add_argument('--race-on-fallback', type=Fraction, default=Fraction(1),
                        help='conditional chance of a refused shared call after direct fallback on row zero')
    args = parser.parse_args()
    require(0 <= args.chance <= 1 and 0 <= args.race_on_fallback <= 1 and args.delay_price > 0,'invalid delay assumptions')
    raw = args.archive.read_bytes()
    require(sha256(raw).hexdigest() == ARCHIVE, 'different paired receipt archive')
    data = json.loads(raw)
    rows = analyze(data)
    controls(data)
    note = Path(__file__).with_suffix('.md').read_text()
    check_note(note, rows)
    rejected(lambda: check_note(note.replace('398,944','398,945'), rows), 'phase table')
    rejected(lambda: check_note(note.replace('1,950,279','1,950,280'), rows), 'evidence growth')
    print('Local DirectP3Lab. Counterfactual mixed routes at fixed row charges, all other rows settle directly.')
    print(f'Assumed success {args.chance}, delay price {args.delay_price} gas/s. Monetary fees excluded.')
    print('width rate phase | clean k margin | stale k margin | min delta | wait s | race loss | 8M headroom | race saving')
    for key,(clean,stale,minimum,loss,room,saving) in rows.items():
        wait = args.chance * minimum / args.delay_price
        print(*key,'|',*clean,'|',*stale,'|',minimum,'|',f'{float(wait):.5f}','|',loss,'|',room,'|',saving)
    print(f'Row zero only, conditional duplicate chance {args.race_on_fallback} after fallback.')
    print('width rate phase | success chance needed at zero delay | max wait s')
    for run in data['runs']:
        for p in run['phases']:
            hurdle, wait = race_budget(p, args.chance, args.race_on_fallback, args.delay_price)
            require(race_budget(p, hurdle, args.race_on_fallback, args.delay_price)[1] == 0, 'zero margin')
            require(race_budget(p, Fraction(1), Fraction(1), 1)[1] ==
                    p['control'][0] - p['spends'][0]['gas'], 'certain completion')
            print(run['result']['width'],p['rate'],'exit' if p['exit'] else 'transfer',
                  '|',f'{float(hurdle):.2%}','|',f'{float(wait):.5f}')
    if args.hbox:
        hbox(args.hbox, note)


if __name__ == '__main__':
    main()
